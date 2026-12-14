-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower
import Vive.Compiler.Service
import Vive.Compiler.HostCall.Command

namespace Vive.Compiler

/-- Identify the service route and the launch flags passed to its parser. -/
def Service.flags? (p : Core.Checked) (args : List String)
    (resolve : String → Core.Result String := Except.ok) : Option (List String) :=
  let named := (HostCall.splitRunArgs args).toOption.bind fun (positions,_) => positions.head?
  let flags := if args.head? == some "main" then args.drop 1 else args
  let observe := flags.head? == some "--observe"
  let main := named.isNone || named == some "main"
  if observe || (main && (resolve "main").toOption.any (Service.selected p ·)) then
    some (if observe then flags.drop 1 else flags)
  else none

@[simp] theorem Service.flags_observe : Service.flags? p ("--observe" :: flags) resolve = some flags := by
  have no : ("--observe" == "main") = false := by decide
  simp [flags?,no]

def reference (p : Core.Checked) (args : List String)
    (resolve : String → Core.Result String := Except.ok)
    (names : String → Option String := fun _ => none) : Core.Result String :=
  match Service.flags? p args resolve with
  | none => HostCall.runEntry p args resolve names Core.Checked.reachable
  | some flags => do
    let options ← Vive.Runtime.Service.RunOptions.parse {} flags
    let name ← resolve "main"
    Service.run (← p.reachable name) options name

end Vive.Compiler
