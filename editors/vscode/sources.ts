import path from 'node:path'
import fs from 'node:fs/promises'
import type {Files, Snapshot} from './core/types.ts'
import {hash} from './core/text.ts'

export const suffixes = ['.cpp', '.cc', '.cxx', '.C', '.hh', '.hpp', '.hxx', '.h']

export function inside(root: string, filename: string) {
  const name = path.relative(root, filename)
  if (!name || name === '..' || name.startsWith('..' + path.sep) || path.isAbsolute(name)) {
    throw Error('This input is outside the selected source folder. Open the common parent as a trusted workspace.')
  }
  return name
}

// Capture local includes recursively, using the open buffer for every
// edited header as well as for the file that owns the rule. FTLC reports
// its actual dependencies, which are compared with this snapshot too.
export async function inputs(file: string, directory: string, visible: (file: string) => string | undefined): Promise<Files> {
  const names = new Set<string>()
  const optional = new Set<string>()
  const visit = async (filename: string) => {
    const name = inside(directory, filename)
    if (names.has(name) || optional.has(name)) return
    if (names.size + optional.size >= 1024) throw Error('More than 1024 source files in a single check.')
    let text = visible(filename)
    if (text === undefined) {
      try {
        if (!(await fs.lstat(filename)).isFile()) throw Error('Expected a regular source file.')
        text = await fs.readFile(filename, 'utf8')
      } catch (error) {
        if ((error as NodeJS.ErrnoException).code !== 'ENOENT' || filename === file) throw error
        optional.add(name)
        return
      }
    }
    names.add(name)
    for (const match of text.matchAll(/^\s*#\s*include\s*"([^"\r\n]+)"/gm)) {
      await visit(path.resolve(path.dirname(filename), match[1]))
    }
  }
  await visit(file)
  const name = inside(directory, file)
  const stem = name.slice(0, -path.extname(name).length)
  for (const suffix of ['.antt', '.proof.antt']) optional.add(stem + suffix)
  return {directory, file: name, names: [...names], optional: [...optional]}
}

export async function materialize(folder: string, snapshot: Snapshot) {
  const directory = path.join(folder, 'source')
  await fs.mkdir(directory, {mode: 0o700})
  for (const [name, data] of Object.entries(snapshot.files)) {
    const filename = path.resolve(directory, name)
    if (inside(directory, filename) !== name) throw Error('Unexpected snapshot path.')
    await fs.mkdir(path.dirname(filename), {recursive: true, mode: 0o700})
    await fs.writeFile(filename, data, {flag: 'wx', mode: 0o600})
  }
  return path.join(directory, snapshot.file)
}

export function identity(snapshot: Snapshot) {
  return hash(JSON.stringify([snapshot.file, Object.keys(snapshot.files).sort().map(name => [name, hash(snapshot.files[name])])]))
}
