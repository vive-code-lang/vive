-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load

namespace Vive.Compiler

/-- A user-selected entry and the physical snapshot read by the compiler. -/
structure CommandSource where
  path : System.FilePath
  files : Source.Files

def CommandSource.capture (file : System.FilePath) (choices : Source.Implementations := {}) :
    IO CommandSource := do
  let path ← Surface.ModuleGraph.entryPath file
  let files ← Source.load path (choices := choices)
  if path == file then return ⟨path,files⟩
  let dir ← IO.currentDir
  let label := Surface.ModuleGraph.entryLabel file.toString
  -- A newly created local file can shadow the bundled entry on the next build.
  let selected := files.texts.head!.1
  let aliases := files.aliases.push ((dir / file).toString, selected)
  let aliases := if label == file.toString || label == path.toString then aliases
    else aliases.push ((dir / label).toString, selected)
  return ⟨path,{files with aliases}⟩

def CommandSource.load (file : System.FilePath) (choices : Source.Implementations := {}) :
    IO Core.Checked := do
  Compiler.load (← Surface.ModuleGraph.entryPath file) (choices := choices)

def CommandSource.query (path : String) (render : Core.Checked → Frontend.Result String) : IO UInt32 := do
  try
    IO.println (← IO.ofExcept (render (← CommandSource.load path)))
    return 0
  catch err => IO.eprintln (toString err); return 1

end Vive.Compiler
