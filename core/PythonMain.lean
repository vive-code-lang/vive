-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.FileCommand
import Vive.Compiler.NativeCommand
import Vive.Compiler.Package.Command
import Vive.Editor.Server
import Vive.Surface.Driver

open Vive

private def wheelCommand : List String → IO UInt32
  | ["serve"] => Compiler.Package.command ["serve"]
  | "lsp" :: args => Editor.command args
  | "surface" :: args => Surface.Driver.run args
  | args@("signature" :: _) => Surface.Driver.run args
  | args => Compiler.nativeCommand args

def main := Compiler.FileCommand.run wheelCommand
