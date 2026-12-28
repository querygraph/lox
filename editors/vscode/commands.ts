import * as vscode from 'vscode'
import fs from 'node:fs/promises'
import path from 'node:path'
import {constants} from 'node:fs'
import {documents} from './core/documents.ts'
import {run} from './core/process.ts'
import type {Tools} from './core/types.ts'
import {checkEvidence,validate} from './protocol.ts'
import type {Judged,Report} from './protocol.ts'
import {absolute,invoke} from './runner.ts'

type Json = Record<string, unknown>

export function commands(tools:Tools<Judged>) {
  const {context,register,window,current,log,options}=tools
  const doc=documents(context,'lux-evidence')
  const show=async (title:string,body:unknown)=>{
    const text=typeof body==='string'?body:JSON.stringify(body,null,2)
    await window.showTextDocument(await vscode.workspace.openTextDocument(doc(title,text)),{viewColumn:vscode.ViewColumn.Beside,preview:true})
    return body
  }
  function selected(id?:string) {
    const last=current()
    if (!last) throw Error('Verify a function first.')
    const row=last.result.functions[id||last.id]
    if (!row) throw Error('Select a function from the last check.')
    return {...last,...row}
  }
  async function read(title:string) {
    const files=await window.showOpenDialog({title,filters:{JSON:['json']},canSelectMany:false})
    return files?.[0]?.fsPath
  }
  async function progress<T>(title:string,body:(signal:AbortSignal)=>Promise<T>) {
    const controller=new AbortController()
    return window.withProgress({title:'Lux · '+title,cancellable:true,location:vscode.ProgressLocation.Notification},async(_,token)=>{
      const listener=token.onCancellationRequested(()=>controller.abort())
      try {return await body(controller.signal)}
      finally{listener.dispose()}
    })
  }
  register('openProof',async(id?:string)=>{
    const {raw,entry}=selected(id)
    if (!entry.project || !/^goal-\d+$/.test(entry.project)) throw Error('This function has no generated proof project.')
    await checkEvidence(entry,raw.folder)
    const dir=path.join(raw.folder,'proofs',entry.project,'src')
    const parts=[]
    for(const name of ['Code','Goals','Lib','Spec','Proof']){
      const file=path.join(dir,name+'.antt')
      if (name==='Proof' && !entry.evidence?.sha256['src/Proof.antt']) continue
      parts.push('-- '+name+'.antt\n'+await fs.readFile(file,'utf8'))
    }
    return show('Generated.antt',parts.join('\n'))
  })
  register('reviewRule',async(id?:string)=>{
    const {entry}=selected(id)
    if (!entry.rule) throw Error('This function has no explicit result rule.')
    return show('Rule.json',entry.rule)
  })
  register('copyReview',async(id?:string)=>{
    const {entry,snapshot}=selected(id)
    if (!entry.rule) throw Error('No rule to copy.')
    const review={file:snapshot.file,function:entry.id,digest:entry.rule.digest,contract:entry.rule.contract}
    await vscode.env.clipboard.writeText(JSON.stringify(review,null,2))
    return review
  })
  register('replayProof',async(id?:string)=>{
    const {entry,raw,snapshot}=selected(id)
    await checkEvidence(entry,raw.folder)
    const folder=await fs.mkdtemp(path.join(options().cwd,'replay-'))
    try{
      await fs.cp(path.join(raw.folder,'source'),path.join(folder,'source'),{recursive:true})
      const fresh=await progress('Replaying the selected snapshot',s=>invoke<Report>(options(),
        ['assess',path.join(folder,'source',snapshot.file),'--only',entry.id,'--out',path.join(folder,'proofs')],s))
      await validate({report:fresh,folder,reused:false},snapshot,entry.id)
      if (fresh.functions[0].rule?.digest!==entry.rule?.digest || fresh.functions[0].verdict!=='proved') throw Error('Replay did not confirm this rule.')
      return show('Replay.json',fresh)
    }finally{await fs.rm(folder,{recursive:true,force:true})}
  })
  register('saveReport',async()=>{
    const {raw}=selected()
    const uri=await window.showSaveDialog({title:'Save Portable Verdicts',filters:{JSON:['json']}})
    if (uri) await vscode.workspace.fs.writeFile(uri,Buffer.from(JSON.stringify(raw.report.verdicts,null,2)+'\n'))
  })
  register('reviewCurrent',async()=>{
    const {raw}=selected()
    const file=path.join(raw.folder,'proofs','report.json')
    const jobs=await progress('Reviewing open claims',s=>invoke<Json>(options(),['work',file],s))
    return show('Open-claims.json',jobs)
  })
  register('reviewReport',async()=>{
    const file=await read('Select a saved verdicts-1 or check report')
    if (file) return show('Review.json',await progress('Reading verdicts',s=>invoke<Json>(options(),['work',file],s)))
  })
  for (const [id,operation,first,second] of [
    ['compareReports','compare','Independent baseline','Candidate report'],
    ['checkReplay','status','Saved Rat replay receipt','Independent Rat history']
  ] as const) register(id,async()=>{
    const a=await read(first)
    if (!a) return
    const b=await read(second)
    if (b) return show(operation+'.json',await progress('Comparing saved reports',s=>invoke<Json>(options(),[operation,a,b],s)))
  })
  async function example(){
    const root=context.globalStorageUri.fsPath
    await fs.mkdir(root,{recursive:true})
    const file=path.join(root,'privacy.cpp')
    await fs.copyFile(path.join(context.extensionPath,'example','privacy.cpp'),file,constants.COPYFILE_EXCL)
      .catch(e=>{if(e.code!=='EEXIST') throw e})
    await window.showTextDocument(await vscode.workspace.openTextDocument(file))
    return file
  }
  register('openTypeSecPolicy',example)
  register('runTypeSecExample',async()=>{
    await example()
    return vscode.commands.executeCommand('lux.verifyFunction',undefined,undefined,'search')
  })
  register('runTypeSecDemo',async()=>progress('Checking the policy and a deliberate leak',async s=>{
    const folder=await fs.mkdtemp(path.join(options().cwd,'demo-'))
    try{
      const input=await fs.readFile(path.join(context.extensionPath,'example','privacy.cpp'),'utf8')
      const path1=path.join(folder,'policy.cpp')
      const runOne=async(source:string)=>{
        await fs.writeFile(path1,source)
        return (await invoke<Report>(options(),['assess',path1,'--only','search'],s)).functions[0]
      }
      const expected=await runOne(input),changed=await runOne(input.replace(': false;',': true;'))
      if (expected.verdict!=='proved'||changed.verdict!=='refuted') throw Error('Policy controls failed.')
      return show('TypeSec.json',{policy:expected,disclosure:changed})
    }finally{await fs.rm(folder,{recursive:true,force:true})}
  }))
  let last:Json|undefined
  async function project(suite:boolean){
    const source=window.activeTextEditor?.document.uri
    const folders=vscode.workspace.workspaceFolders
    const folder=(source&&vscode.workspace.getWorkspaceFolder(source)) || (folders?.length===1?folders[0]:await window.showWorkspaceFolderPick())
    if (!folder) return
    const root=folder.uri.fsPath
    const dirty=()=>vscode.workspace.textDocuments.some(d=>d.isDirty && d.uri.fsPath.startsWith(root+path.sep))
    if (dirty()) throw Error('Save project inputs before checking the full build.')
    const dest=await fs.mkdtemp(path.join(options().cwd,'project-'))
    const result=await progress(suite?'Testing PluPlu':'Verifying PluPlu',s=>invoke<Json>(options(),
      ['build',root,...(suite?['--suite']:[]),'--out',path.join(dest,'build')],s,'',line=>log.appendLine(line)))
    if (dirty()) throw Error('Project inputs changed during verification.')
    last={source:root,artifacts:path.join(dest,'build'),coverage:result.coverage,claims:result.claims,
      suite:result.suite,drivers:result.drivers,scope:'Build coverage and per-claim evidence. Other functions remain outside the result proofs.'}
    return show('PluPlu.json',last)
  }
  register('verifyProject',()=>project(false))
  register('testProject',()=>project(true))
  register('showCoverage',async()=>last?show('Coverage.json',last):project(false))
  async function rat(cwd:string,args:string[]){
    const command=absolute(options().ratExecutable,'rat')
    const env={...process.env,PATH:(process.env.PATH||'')+path.delimiter+path.join(process.env.HOME||'','.cargo','bin')}
    const ended=await progress('Running Rat',signal=>run({command,cwd,args:[...args,'--json'],env},'',signal))
    let data
    try{data=JSON.parse(ended.out)}catch{throw Error((ended.err||ended.out||'Rat returned no report').slice(0,1000))}
    return show('Rat.json',{exit:ended.status,diagnostics:ended.err,report:data})
  }
  register('reviewRelease',async()=>{
    const name=await window.showInputBox({title:'Den release',prompt:'Package with version, for example rox:percent-encoding@2.3.2'})
    if (name && /^[\w][\w@.:+-]*$/.test(name)) return rat(options().cwd,['info',name,'--functions'])
  })
  register('verifyRattle',async()=>{
    const active=window.activeTextEditor?.document
    const root=active&&vscode.workspace.getWorkspaceFolder(active.uri)?.uri.fsPath
    if (!active || !root || !active.fileName.endsWith('.rt')) throw Error('Open a Rattle file in its package first.')
    let folder=path.dirname(active.fileName)
    for (;;){
      if (await fs.stat(path.join(folder,'rat.toml')).then(s=>s.isFile(),()=>false)) break
      if (folder===root||folder===path.dirname(folder)) throw Error('No rat.toml inside this workspace.')
      folder=path.dirname(folder)
    }
    if (vscode.workspace.textDocuments.some(d=>d.isDirty&&d.fileName.startsWith(folder+path.sep))) throw Error('Save Rattle package inputs first.')
    return rat(folder,['prove','--locked',...(options().fresh?['--fresh']:[])])
  })
}
