import path from 'node:path'
import {workspace,Uri} from 'vscode'
import type {Adapter} from './core/types.ts'
import {hash} from './core/text.ts'
import {inputs,suffixes} from './sources.ts'
import {Checks,outline,setup} from './runner.ts'
import {read,rule} from './protocol.ts'
import type {Judged,Outline,Raw} from './protocol.ts'
import {commands} from './commands.ts'

export function create():Adapter<Outline,Raw,Judged>{
  const checks=new Checks()
  return {
    id:'lux', name:'Lux', extension:'.cpp', extensions:suffixes,
    outline, setup, read, rule, commands,
    example:'example/volume.cpp',
    capture({file}){
      const root=workspace.getWorkspaceFolder(Uri.file(file))?.uri.fsPath || path.dirname(file)
      return inputs(file,root,name=>workspace.textDocuments.find(d=>d.uri.scheme==='file'&&d.fileName===name && d.isDirty)?.getText())
    },
    affectsOutline:file=>/\.(h|hh|hpp|hxx|inc|antt)$/.test(file),
    agrees:(snapshot,data)=>data.source===hash(snapshot.files[snapshot.file]),
    check:q=>checks.check(q),
    dispose:()=>checks.dispose()
  }
}
