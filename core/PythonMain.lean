-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Inspect
import Vive.Compiler.NativeCommand
import Vive.Compiler.Package.Command
import Vive.Compiler.LoopReport
import Vive.Surface.Driver

open Vive

def main : List String → IO UInt32
  | ["serve"] => Compiler.Package.command ["serve"]
  | args@("signature" :: _) => Surface.Driver.run args
  | "inspect" :: args => Compiler.Inspect.command args
  | "loops" :: args => Compiler.LoopReport.command args
  | ["check", file] => do
    try
      let p ← Compiler.load file
      IO.println s!"checked {p.procs.length} procedures"
      return 0
    catch err => IO.eprintln (toString err); return 1
  | args => Compiler.nativeCommand args
