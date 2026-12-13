-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower
import Vive.Compiler.Service
import Vive.Compiler.HostCall.Command

namespace Vive.Compiler

/-- Identify the service route and the launch flags passed to its parser. -/
def Service.flags? (p : Core.Checked) (args : List String) : Option (List String) :=
  let named := (HostCall.splitRunArgs args).toOption.bind fun (positions,_) => positions.head?
  let flags := if args.head? == some "main" then args.drop 1 else args
  let observe := flags.head? == some "--observe"
  if observe || (Service.selected p && (named.isNone || named == some "main")) then
    some (if observe then flags.drop 1 else flags)
  else none

@[simp] theorem Service.flags_observe : Service.flags? p ("--observe" :: flags) = some flags := by
  have no : ("--observe" == "main") = false := by decide
  simp [flags?,no]

def reference (p : Core.Checked) (args : List String)
    (resolve : String → Core.Result String := Except.ok) : Core.Result String := do
  if let some flags := Service.flags? p args then
    let options ← Vive.Runtime.Service.RunOptions.parse {} flags
    return ← Service.run (← p.reachable "main") options
  HostCall.runEntry p args resolve

end Vive.Compiler
