-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.AdmissionInstances
import Lean

open Lean Vive.Core

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def sample (ty : Ty) (requests : List Nat) : Proc :=
  {name := "adapter", params := ["T"], args := [{name := "x",ty,live := true}],
   locals := [],yes := ["x"],no := ["x"],labels := [],body := #[],location := "<adapter>",requiredReadOnly := requests}

private def adapters : IO Unit := do
  let replacement : List Slot := [{name := "different",ty := .word,live := true}]
  require ((sample .word [0]).requiredReadOnlyFor replacement == [1]) "missing scalar request was erased"
  require ((sample (.var "T") [0]).requiredReadOnlyFor replacement == [1]) "missing abstract request was erased"
  require ((sample .word [9]).requiredReadOnlyFor replacement == [1]) "malformed request was erased"
  require ((sample (.named "mutslice" [.word]) [0]).requiredReadOnlyFor replacement == []) "fixed child root did not lower"

private def inspect (path kind : String) : IO Json := do
  let graph ← Vive.Compiler.load path
  require (graph.residentEdits.length == 1) "expected exactly one generated resident worker"
  let (workerName,resident) := graph.residentEdits.head!
  let original ← IO.ofExcept (graph.procedure resident.target)
  let worker ← IO.ofExcept (graph.procedure workerName)
  let expected := if kind == "edit" then [1] else [0,1]
  require (original.decl.requiredReadOnly == expected) "original callback request changed"
  require (worker.decl.requiredReadOnly == [4] && resident.stateArgs == [4]) "extra readonly request did not move to formal4"
  require (worker.decl.args.length == 5) "unexpected generated resident frame"
  let calls := worker.code.toList.filterMap fun
    | .step (.call name _ args _) .. => if name == resident.target then some args else none
    | _ => none
  require (calls.length == 1) "generated worker no longer invokes its original callback once"
  let actuals := calls.head!
  require (actuals.length == 2 && actuals[1]? == some 4) "callback extra actual lost its identity"
  let some item := (worker.decl.slots[actuals.head!]? : Option Slot) |
    throw (IO.userError "missing moved resident slot")
  require (actuals.head! ≥ worker.decl.args.length && item.name == "item") "callback did not receive the moved local resident"
  let mut concrete := false
  if kind == "generic" then
    require (original.decl.params == ["T"]) "generic source parameter missing"
    let instances ← IO.ofExcept (graph.methodInstances (visitOrdinary := true))
    let names := AdmissionInstances.nameInstances graph instances
    let some concreteName := names.lookup ⟨resident.target,[.word]⟩ |
      throw (IO.userError "missing actual concrete-word callback instance")
    let (safety,_,_) ← IO.ofExcept (AdmissionInstances.prepare graph instances (graph.procs.map (·.decl)))
    let callback ← IO.ofExcept (safety.procedure concreteName)
    require (callback.decl.params.isEmpty && callback.decl.requiredReadOnly == [0,1] &&
      (callback.decl.args[0]?).any (·.ty == .word)) "concrete word request was not preserved"
    IO.ofExcept (ScalarInputs.checkRequiredReadOnly safety)
    concrete := true
  return Json.mkObj [("kind",toJson kind),("original",toJson original.decl.name),
    ("original_requests",toJson original.decl.requiredReadOnly),("worker",toJson workerName),
    ("worker_requests",toJson worker.decl.requiredReadOnly),("concrete_word_checked",toJson concrete)]

def main (args : List String) : IO UInt32 := do
  try
    adapters
    let [one,"readonly",two,"edit",three,"generic"] := args |
      throw (IO.userError "expected readonly/edit/generic path-label pairs")
    let ordinary ← inspect one "readonly"
    let editable ← inspect two "edit"
    let generic ← inspect three "generic"
    let programs := [ordinary,editable,generic]
    IO.println ((Json.mkObj [("status",toJson "passed"),("adapter_controls",toJson (4 : Nat)),
      ("programs",toJson programs)]).compress)
    return (0 : UInt32)
  catch error =>
    IO.eprintln s!"{error}"
    return (1 : UInt32)
