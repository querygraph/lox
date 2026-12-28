import fs from 'node:fs/promises'
import path from 'node:path'
import {hash} from './core/text.ts'
import type {Found, FunctionList, Result, Row, Rule, Snapshot, Verdict} from './core/types.ts'
import {headline, verdicts} from './core/verdicts.ts'
import {inside} from './sources.ts'

export type Outline = FunctionList & {format: 'lox-functions-1'}
export interface Entry {
  id: string
  line: number
  signature: string
  message: string
  detail?: string
  verdict: Verdict
  given: string[]
  asked: string[]
  project?: string
  export?: string
  example?: {inputs: number[], result: number, observed: number, expected: number}
  rule?: {digest: string, title: string, contract: {signature: string, rules: string[], spec: string}}
  evidence?: {claim: string, kernels: string[], tools: string[], sha256: Record<string, string>}
}
export interface Report {
  format: 'lox-assessment-1'
  status: string
  file: string
  source: string
  inputs: Record<string, string>
  compiler: string
  libclang: string
  ftlc: string
  functions: Entry[]
  verdicts: unknown
}
export interface Raw {report: Report, folder: string, reused: boolean}
export interface Judged extends Found {entry: Entry, raw: Raw}

const sha = /^[a-f0-9]{64}$/
const kernels = ['61008ed2c260628a2a73fdce1643d9cdcaeb02d94f9e0acd66c128da80c577f8',
  '388fc89b22a125f72d275cb5bb737d1a2d8ff206ea02c2fe69ac8119aa8a3be7']
const bad = (why: string) => Error('Incomplete Lox evidence. ' + why)

export async function checkEvidence(row: Entry, folder: string) {
  if (row.verdict !== 'proved') return
  const e = row.evidence
  if (!e || !row.rule || !row.asked?.length || !sha.test(row.rule.digest) ||
      !/^goal-\d+$/.test(row.project || '') || !/^[A-Za-z_]\w*$/.test(row.export || '') ||
      e.claim !== 'lox.checked_' + row.export || e.kernels?.join() !== 'new,proved' ||
      e.tools?.join() !== kernels.join()) throw bad('The claim or kernel identity is missing.')
  const project = path.join(folder, 'proofs', row.project!)
  const artifacts = ['src/Word.antt','src/Lib.antt','src/Goals.antt','src/Code.antt','src/Spec.antt','antt-project.json','kernels.log']
  if (Object.hasOwn(e.sha256, 'src/Proof.antt')) artifacts.push('src/Proof.antt')
  const docs = new Map<string, string>()
  for (const name of artifacts) {
    const bytes = await fs.readFile(path.join(project, name))
    if (hash(bytes) !== e.sha256?.[name]) throw bad(name + ' changed.')
    docs.set(name, bytes.toString())
  }
  const log = docs.get('kernels.log')!.split('----- Lox replay -----\n').at(-1)!
  const line = '"' + e.claim + '" : "lox.Goals.Goal_' + row.export + '"\n'
  if (log.split(line).length !== 2 || !/^-- it rests on \d+ other items?; items that took an answer from native code: 0; axioms: none$/m.test(log.split(line)[1].split('\n')[0]) ||
    !log.endsWith('\npassed\n') || [...log.matchAll(/^kernel: (.+)$/gm)].map(m => m[1]).join() !== 'new,proved' ||
    docs.get('src/Spec.antt') !== row.rule.contract.spec ||
    !docs.get('src/Goals.antt')!.includes('Code.' + row.export + ' ') ||
    !docs.get('src/Lib.antt')!.includes('checked_' + row.export + ' : Goals.Goal_' + row.export + '\n')) {
    throw bad('The exact source rule was not confirmed by both kernels.')
  }
}

export async function validate(raw: Raw, snapshot: Snapshot, only?: string) {
  const r = raw.report
  if (r.format !== 'lox-assessment-1' || r.source !== hash(snapshot.files[snapshot.file]) ||
      r.file !== path.basename(snapshot.file) || !Array.isArray(r.functions) || !r.functions.length ||
      !sha.test(r.compiler) || !r.ftlc.startsWith('ftlc ') || r.inputs[r.file] !== r.source) throw bad('The report is for another input.')
  const root = path.join(raw.folder,'source')
  const real = await fs.realpath(root)
  for (const [name, digest] of Object.entries(r.inputs)) {
    const file = inside(real,path.resolve(real,path.dirname(snapshot.file),name))
    if (!Object.hasOwn(snapshot.files, file) || hash(snapshot.files[file]) !== digest) throw bad('Untracked or changed input ' + file)
  }
  if (only && (r.functions.length !== 1 || r.functions[0].id !== only)) throw bad('The selected function changed.')
  const seen = new Set<string>()
  for (const row of r.functions) {
    if (!row.id || seen.has(row.id) || !Object.hasOwn(verdicts,row.verdict) || !Number.isInteger(row.line) || row.line < 1 ||
        typeof row.message !== 'string' || (row.verdict === 'refuted' && (!row.example || row.example.observed === row.example.expected))) {
      throw bad('Unknown or incomplete verdict.')
    }
    seen.add(row.id)
    await checkEvidence(row,raw.folder)
  }
  return raw
}

export function read(raw: Raw, snapshot: Snapshot, id: string): Result<Judged> {
  const found: Result<Judged> = {functions:Object.create(null),problems:[],rows:[]}
  const {report} = raw
  const proved = report.functions.filter(f => f.verdict === 'proved').length
  found.rows.push({label: raw.reused ? 'Reused unchanged evidence' : 'Fresh assessment',icon:'history',
    detail: proved + ' of ' + report.functions.length + ' rules proved',tooltip: report.ftlc + '\n' + report.libclang})
  for (const entry of report.functions) {
    const place = {file:snapshot.file,line:entry.line}
    const verdict = entry.verdict
    const sentence = entry.message.split('\n')[0].slice(0,230)
    const rows: Row[] = [
      {label: entry.id, detail: entry.signature, place, icon:'symbol-method'},
      ...entry.given.map(label => ({label,place,icon:'info'})),
      ...entry.asked.map(label => ({label,place,icon:'checklist'}))
    ]
    if (entry.example) rows.push({label:'Counterexample',detail:JSON.stringify(entry.example),place,icon:'error'})
    if (entry.evidence) rows.push({label:'AnTT · new and proved', detail:'No axioms or native extensions', icon:'verified',run:'openProof',arguments:[entry.id]})
    if (entry.project) rows.push({label:'Open generated AnTT',icon:'file-code',run:'openProof',arguments:[entry.id]})
    if (entry.rule) rows.push({label:'Review the rule',run:'reviewRule',arguments:[entry.id],icon:'law'})
    if (verdict !== 'proved') {
      found.problems.push({place,severe:verdict==='refuted',message:entry.message,code:verdict})
      rows.push({label:sentence,tooltip:entry.detail || entry.message,place,icon:verdicts[verdict].icon})
    }
    found.functions[entry.id]={verdict,sentence,place,entry,raw,rows,facts:{reused:raw.reused,claim:entry.evidence?.claim,example:entry.example}}
    const {icon}=headline({verdict,sentence},'none')
    found.rows.push({label:entry.id,detail:sentence,tooltip:entry.message,icon,open:entry.id===id,children:rows})
  }
  found.rows.push({label:'Scope',detail:'Active FTLC configuration',icon:'info',children:[
    {label:'Included',detail:'Selected pure word bodies and inlined helpers'},
    {label:'Outside the result rules',detail:'Other code, I/O, compiler behavior and pointer validity'},
    {label:'Review open claims',run:'reviewCurrent',icon:'list-unordered'}]})
  return found
}

export function rule(result: Result<Judged>,id: string): Rule | null | undefined {
  const entry=result.functions[id]?.entry
  if (!entry) return null
  if (!entry.rule) return entry.verdict==='unknown' ? null : undefined
  const {title,digest,contract}=entry.rule
  return {title,digest,contract,rows:[{label:contract.signature,icon:'symbol-method'},
    ...contract.rules.map(label => ({label,icon:'law'})), {label:'Inspect specification',run:'reviewRule',arguments:[id],icon:'file-code'}]}
}
