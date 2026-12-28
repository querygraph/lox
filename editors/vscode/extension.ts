import type {ExtensionContext} from 'vscode'
import {install} from './core/editor.ts'
import {create} from './adapter.ts'

export const activate=(context:ExtensionContext)=>install(context,create())
