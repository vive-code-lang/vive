-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Compiler.Service
import Vive.Core.Reference.WordEntry

namespace Vive.Compiler

def _root_.Vive.Core.Checked.checkExecutable (p : Core.Checked) : Frontend.Result Unit := do
  discard <| p.entry "main"
  if p.serviceMain then
    discard <| Service.entry p
  else Core.Reference.checkMain p

def _root_.Vive.Core.Checked.reference (p : Core.Checked) (args : List String) : Frontend.Result String := do
  let named := (Core.Reference.splitRunArgs args).toOption.bind fun (positions,_) => positions.head?
  let flags := if args.head? == some "main" then args.drop 1 else args
  let observe := flags.head? == some "--observe"
  if observe || (p.serviceMain && (named.isNone || named == some "main")) then
    let options ← Vive.Runtime.Service.RunOptions.parse {} (if observe then flags.drop 1 else flags)
    return ← Service.run (← p.reachable "main") options
  Core.Reference.runEntry p args

end Vive.Compiler
