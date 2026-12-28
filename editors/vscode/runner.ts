import {constants} from 'node:fs'
import fs from 'node:fs/promises'
import path from 'node:path'
import {run} from './core/process.ts'
import {hash} from './core/text.ts'
import type {Options, Question, Row} from './core/types.ts'
import {identity, materialize} from './sources.ts'
import {checkEvidence, validate} from './protocol.ts'
import type {Outline, Raw, Report} from './protocol.ts'

export function absolute(value: unknown, fallback: string) {
  if (!value) return fallback
  if (typeof value !== 'string' || !path.isAbsolute(value)) throw Error('Choose an absolute path in Lux settings.')
  return value
}

function tools(options: Options) {
  const bin = path.join(options.extension,'bin')
  const command = absolute(options.executable,path.join(bin,'lux'))
  const env: NodeJS.ProcessEnv = {...process.env}
  const extras = ['/opt/homebrew/bin','/usr/local/bin',path.join(process.env.HOME || '', '.cargo','bin')]
  env.PATH = [...(env.PATH || '').split(path.delimiter).filter(Boolean), ...extras].join(path.delimiter)
  env.FTLC=absolute(options.ftlc,path.join(bin,'ftlc'))
  if (options.clang) env.CLANGXX=absolute(options.clang,'')
  if (options.libclang) env.LIBCLANG_PATH=absolute(options.libclang,'')
  if (typeof options.anttContainer === 'string' && options.anttContainer) {
    if (!/^[\w][.\w-]*$/.test(options.anttContainer)) throw Error('Expected a Docker container name.')
    delete env.LUX_ANTT_IMAGE
    env.ANTT_CONTAINER=options.anttContainer
  } else {
    env.LUX_ANTT_IMAGE=path.join(options.extension,'runtime','vox-antt-linux-amd64.tar.gz')
  }
  return {command,env,cwd:options.cwd}
}

export async function invoke<T>(options: Options, args: string[], signal: AbortSignal, input='', progress?: (s:string)=>void): Promise<T> {
  const tool=tools(options)
  await fs.access(tool.command,constants.X_OK)
  const ended=await run({...tool,args:[...args,'--json','--timeout',String(options.timeout || 120),'--jobs',String(options.jobs || 2)]},input,signal,progress)
  let parsed: {error?:string, status?:string}
  try {parsed=JSON.parse(ended.out)}
  catch {throw Error((ended.err || ended.out || 'Lux stopped without a report.').slice(0,1800))}
  if (parsed.error) throw Error(parsed.error.slice(0,2400))
  const expected=args[0]==='status' ? (parsed.status==='proved'?0:1)
    : args[0]==='compare' ? (Number((parsed as {losses?:number}).losses)>0?1:0)
    : parsed.status==='refused' ? 1 : parsed.status==='inconclusive' ? 2 : 0
  if (ended.status!==expected) throw Error('The process exit and Lux verdict disagree.')
  return parsed as T
}

export async function outline({file,text,options,signal}:{file:string,text:string,options:Options,signal:AbortSignal}) {
  const data=await invoke<Outline>(options,['functions',file,'--stdin'],signal,text)
  if (data.format!=='lux-functions-1') throw Error('This extension needs a compatible native Lux binary.')
  return data
}

async function key(q: Question) {
  const {command,env}=tools(q.options)
  const paths=[command,env.FTLC,env.LUX_ANTT_IMAGE,env.CLANGXX,env.LIBCLANG_PATH].filter((s):s is string=>!!s)
  const toolsUsed=await Promise.all(paths.map(async p=>{
    const s=await fs.stat(p)
    return [p,s.size,s.mtimeMs,s.ctimeMs,s.ino]
  }))
  return hash(JSON.stringify([q.snapshot.directory,identity(q.snapshot),toolsUsed,q.options,q.whole ? null : q.id]))
}

export class Checks {
  readonly cache=new Map<string, Raw>()
  async check(q:Question):Promise<Raw>{
    const {signal,options,progress,snapshot,whole,id}=q
    signal.throwIfAborted()
    const token=await key(q)
    const only=whole ? undefined : id
    const prior=this.cache.get(token)
    if (!options.fresh && prior) {
      progress('Comparing the snapshot and proof files')
      try {
        const verified=await validate({...prior,reused:true},snapshot,only)
        signal.throwIfAborted()
        return verified
      } catch {this.cache.delete(token)}
    }
    signal.throwIfAborted()
    const folder=await fs.mkdtemp(path.join(options.cwd,'check-'))
    try {
      const file=await materialize(folder,snapshot)
      progress('Compiling the snapshot with FTLC and checking result rules with AnTT')
      const report=await invoke<Report>(options,['assess',file,...(only?['--only',only]:[]),'--out',path.join(folder,'proofs')],signal,'',progress)
      const raw=await validate({folder,report,reused:false},snapshot,only)
      if (report.status==='checked' && token===await key(q)) {
        this.cache.set(token,raw)
        if (this.cache.size>12) this.cache.delete(this.cache.keys().next().value!)
      }
      return raw
    } catch (err) {
      if (signal.aborted) this.cache.clear()
      await fs.rm(folder,{force:true,recursive:true})
      throw err
    }
  }
  dispose(){this.cache.clear()}
}

export async function setup({options,signal,progress}:{options:Options,signal:AbortSignal,progress:(s:string)=>void}):Promise<Row[]> {
  const folder=await fs.mkdtemp(path.join(options.cwd,'setup-'))
  try{
    progress('Compiling a built-in C++ example and replaying both kernels')
    const result=await invoke<Report>(options,['doctor','--out',path.join(folder,'proofs')],signal)
    if (result.status!=='checked' || result.functions?.length!==1 || result.functions[0].verdict!=='proved') {
      throw Error(result.functions?.[0]?.message || 'Expected one verified setup theorem.')
    }
    await checkEvidence(result.functions[0],folder)
    return [result.ftlc.split('\n')[0], result.libclang, 'AnTT · new and proved · no axioms'].map(label=>({label,icon:'pass'}))
  } finally {await fs.rm(folder,{force:true,recursive:true})}
}
