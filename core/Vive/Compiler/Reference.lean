-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Compiler.Service
import Vive.Core.Reference.WordEntry

namespace Vive.Compiler

def checkExecutable (p : Core.Checked) : Frontend.Result Unit := do
  discard <| p.entry "main"
  if Service.selected p then
    discard <| Service.entry p
  else Core.Reference.checkMain p

/-- Identify the service route and the launch flags passed to its parser. -/
def Service.flags? (p : Core.Checked) (args : List String) : Option (List String) :=
  let named := (Core.Reference.splitRunArgs args).toOption.bind fun (positions,_) => positions.head?
  let flags := if args.head? == some "main" then args.drop 1 else args
  let observe := flags.head? == some "--observe"
  if observe || (Service.selected p && (named.isNone || named == some "main")) then
    some (if observe then flags.drop 1 else flags)
  else none

@[simp] theorem Service.flags_observe : Service.flags? p ("--observe" :: flags) = some flags := by
  have no : ("--observe" == "main") = false := by decide
  simp [flags?,no]

def reference (p : Core.Checked) (args : List String) : Frontend.Result String := do
  if let some flags := Service.flags? p args then
    let options ← Vive.Runtime.Service.RunOptions.parse {} flags
    return ← Service.run (← p.reachable "main") options
  Core.Reference.runEntry p args

end Vive.Compiler
