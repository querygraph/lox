// Install the built VSIX into a disposable profile and run the installed files.
const fs=require('node:fs')
const path=require('node:path')
const os=require('node:os')
const {execFileSync}=require('node:child_process')
const app='/Applications/Visual Studio Code.app/Contents'
const code=process.env.CODE || (process.platform==='darwin'?path.join(app,'MacOS/Code'):'code')
const cli=process.env.CODE_CLI || (process.platform==='darwin'?path.join(app,'Resources/app/bin/code'):'code')
const profile=fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(),'lox-vscode-')))
const workspace=path.join(profile,'sample workspace')
const settings=path.join(profile,'user/User')
const exts=path.join(profile,'extensions')
const name='lox-0.2.0-'+process.platform+'-'+process.arch+'.vsix'
const file=path.resolve(process.argv[2] || path.join(__dirname,'../target/vsix',name))
try{
  for(const d of [settings,workspace,exts]) fs.mkdirSync(d,{recursive:true})
  fs.writeFileSync(path.join(settings,'settings.json'),JSON.stringify({'update.mode':'none','extensions.autoCheckUpdates':false,'extensions.autoUpdate':false,'workbench.startupEditor':'none','security.workspace.trust.enabled':false,'telemetry.telemetryLevel':'off','files.autoSave':'off'}))
  const common=['--user-data-dir='+path.join(profile,'user'),'--extensions-dir='+exts]
  const env={...process.env}
  for (const k of ['VSCODE_IPC_HOOK_CLI','ELECTRON_RUN_AS_NODE','FTLC','ANTT','ANTT_CONTAINER','ANTT_CORE','LOX_ANTT_IMAGE']) delete env[k]
  execFileSync(cli,[...common,'--install-extension',file],{env,stdio:'inherit',timeout:90000})
  const installed=fs.readdirSync(exts).find(f=>f.startsWith('firstpair.lox-'))
  if(!installed) throw Error('No installed extension found')
  const target=path.join(exts,installed)
  const args=[...common,'--disable-workspace-trust','--disable-gpu','--skip-welcome','--skip-release-notes','--disable-telemetry',
    '--extensionDevelopmentPath='+target,'--extensionTestsPath='+path.join(__dirname,'vscode/test/host.cjs'),workspace]
  execFileSync(code,args,{env,timeout:480000,maxBuffer:1<<25,stdio:'inherit'})
  if(!fs.existsSync(path.join(workspace,'success'))) throw Error('The extension host did not finish all checks')
  console.log('Passed the installed VSIX extension-host tests.')
}finally{
  fs.rmSync(profile,{recursive:true,force:true})
}
