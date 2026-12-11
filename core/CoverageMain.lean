-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File

open Vive.Compiler

def main (args : List String) : IO UInt32 := do
  let path :: flags := args | IO.eprintln Coverage.usage; return 2
  try return ← Coverage.file path flags
  catch err => IO.eprintln (toString err); return 1
