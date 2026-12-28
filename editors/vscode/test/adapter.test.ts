import assert from 'node:assert/strict'
import {test} from 'node:test'
import fs from 'node:fs/promises'
import path from 'node:path'
import os from 'node:os'
import {capture,same} from '../core/snapshots.ts'
import {inputs,identity,materialize} from '../sources.ts'
import {checkEvidence,read} from '../protocol.ts'
import type {Entry,Raw} from '../protocol.ts'

test('nested dirty headers are captured, watched and compared',async t=>{
  const d=await fs.mkdtemp(path.join(os.tmpdir(),'lux-test-'))
  t.after(()=>fs.rm(d,{recursive:true,force:true}))
  const header=path.join(d,'inc','x.h')
  await fs.mkdir(path.dirname(header))
  await fs.writeFile(header,'unsigned x();')
  const f=path.join(d,'main.cpp')
  await fs.writeFile(f,'#include "inc/x.h"\nunsigned y() {return x();}')
  const files=await inputs(f,d,()=>undefined)
  const get=(dirty:boolean)=>capture(d,files.file,files.names,name=>dirty&&name===header?{dirty:true,text:'unsigned x() {return 1;}'}:undefined,files.optional)
  const a=await get(false),b=await get(true)
  assert.ok(!same(a,b) && b.dirty && b.watched.has(header))
  assert.notEqual(identity(a),identity(b))
  await materialize(d,b)
  assert.equal(await fs.readFile(path.join(d,'source','inc','x.h'),'utf8'),'unsigned x() {return 1;}')
  await assert.rejects(inputs(f,d,()=> '#include "../file.h"'),/outside/)
})
test('an asserted green result without a replay is not accepted',async()=>{
  await assert.rejects(checkEvidence({verdict:'proved'} as Entry,'/'),/Incomplete/)
})
test('unknown is visible next to an open contract',()=>{
  const functions=[{id:'f',verdict:'open',line:2,asked:[],given:[],message:'No rule'},{id:'g',verdict:'unknown',line:4,asked:[],given:[],message:'Unknown body'}]
  const raw:Raw={folder:'',reused:false,report:{format:'lux-assessment-1',status:'refused',file:'a.cpp',source:'',inputs:{},compiler:'',ftlc:'',libclang:'',verdicts:null,
    functions:functions.map((row,i)=>({...row,verdict:i?'unknown':'open',signature:'unsigned (unsigned)'}))}}
  const out=read(raw,{directory:'',file:'a.cpp',dirty:false,files:{},watched:new Set()},'f')
  assert.equal(out.problems.length,2)
  assert.equal(out.functions.g.verdict,'unknown')
})
test('the manifest offers the shared verification and review commands',async()=>{
  const data=JSON.parse(await fs.readFile(path.join(import.meta.dirname,'..','package.json'),'utf8'))
  const names=data.contributes.commands.map((item:{command:string})=>item.command)
  assert.equal(names.length,new Set(names).size)
  for(const name of ['checkSetup','openExample','verifyFunction','selectFunction','showResults','showOutput','approveRule','forgetRule','exportApprovals','cancel','verifyFile','reviewCurrent','compareReports','checkReplay','reviewReport','reviewRelease','verifyRattle','openProof','reviewRule','copyReview','openTypeSecPolicy','runTypeSecDemo','runTypeSecExample','verifyProject','testProject','showCoverage','replayProof','saveReport']){
    assert.ok(names.includes('lux.'+name),name)
  }
  assert.equal(data.capabilities.untrustedWorkspaces.supported,false)
})
