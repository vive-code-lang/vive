-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.FileCommand
import Vive.Compiler.Opt.Command
import Vive.Compiler.Coverage.Command

open Vive

private def checkoutCommand : List String → IO UInt32
  | "package" :: args => do
    let driver := (← IO.appDir) / "../../.." / "tools/packages/build.py"
    let child ← IO.Process.spawn {cmd := "python3", args := #[driver.toString] ++ args.toArray}
    child.wait
  | "opt" :: args => Compiler.Opt.run args
  | "coverage" :: path :: flags => Compiler.Coverage.launch (path :: flags)
  | _ => Compiler.FileCommand.usage [Compiler.Coverage.usage,
      "vive package (check|build|pack|interface|contract|lock) MANIFEST", Compiler.Opt.usage]

def main := Compiler.FileCommand.run checkoutCommand
