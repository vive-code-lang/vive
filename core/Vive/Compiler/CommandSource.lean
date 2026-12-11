-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load

namespace Vive.Compiler

/-- A user-selected entry and the physical snapshot read by the compiler. -/
structure CommandSource where
  path : System.FilePath
  files : Source.Files

def CommandSource.capture (file : System.FilePath) (choices : Source.Implementations := {}) :
    IO CommandSource := do
  let resolved ← Surface.ModuleGraph.resolveEntry file
  let path := System.FilePath.mk resolved.path
  let files ← Source.load path (choices := choices)
  return ⟨path,{files with aliases := resolved.record files.aliases files.texts.head!.1}⟩

def CommandSource.load (file : System.FilePath) (choices : Source.Implementations := {}) :
    IO Core.Checked := do
  Compiler.load (← Surface.ModuleGraph.entryPath file) (choices := choices)

def CommandSource.query (path : String) (render : Core.Checked → Frontend.Result String) : IO UInt32 := do
  try
    IO.println (← IO.ofExcept (render (← CommandSource.load path)))
    return 0
  catch err => IO.eprintln (toString err); return 1

end Vive.Compiler
