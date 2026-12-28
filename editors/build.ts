import {createHash} from 'node:crypto'
import fs from 'node:fs'
import path from 'node:path'
import os from 'node:os'
import {build} from './vscode/core/dev/build.ts'

const editors=import.meta.dirname
const root=path.dirname(editors)
const platform=process.platform+'-'+process.arch
const ftlcHashes:Record<string,string>={
  'darwin-arm64':'ad6154a6b9c12f1acf630baf93380d8ee3db23deed4c40e633043ec2fb453ada',
  'linux-arm64':'c91b2f2d789e79cff9bae140614f37d9e2641e571e46a59a38cf5e75c5c6ee5b',
  'linux-x64':'7244508f1d3121e284c6c90a952976ba20c1e3168bf7337dc977af154bb9aa7c'
}
if (!ftlcHashes[platform]) throw Error('No pinned PluPlu toolchain for '+platform)
const folder=path.join(editors,'vscode')
const imageName='vox-antt-linux-amd64.tar.gz'
const home=path.join(os.homedir(),'.vscode','extensions')
const images=fs.existsSync(home)?fs.readdirSync(home).filter(p=>p.startsWith('querygraph.vox-')).sort().reverse().map(p=>path.join(home,p,'runtime',imageName)):[]
const pinned=(hash:string,paths:(string|undefined)[],name:string)=>{
  for(const p of paths) if (p && fs.existsSync(p)&&createHash('sha256').update(fs.readFileSync(p)).digest('hex')===hash) return path.resolve(p)
  throw Error('Supply the pinned '+name+' with SHA-256 '+hash)
}
const ftlc=pinned(ftlcHashes[platform],[process.env.FTLC,path.join(root,'.tools/ftlc/bin/ftlc')],'FTLC')
const image=pinned('9eed10cb494f9a5b7b0c7551765ea4f341ee1efc4f582ee9faee5582cc852dc3',
  [process.env.LOX_ANTT_IMAGE,path.join(root,'target',imageName),...images],'LOX_ANTT_IMAGE')
const programs=['bin/lox','bin/ftlc']
const files:Record<string,string>={
  'bin/lox':path.join(root,'target/release/lox'),'bin/ftlc':ftlc,
  ['runtime/'+imageName]:image,'LICENSE.txt':path.join(editors,'LICENSE'),'NOTICE.txt':path.join(editors,'NOTICE')
}
for (const name of ['volume.cpp','privacy.cpp']) files['example/'+name]=path.join(folder,'example',name)
const output=build({folder,types:path.join(editors,'tsconfig.json'),files,programs,platform,out:path.join(root,'target','vsix')})
console.log(output)
