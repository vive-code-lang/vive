-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.AdmissionInstances

open Vive.Core Vive.Core.AdmissionInstances

/-! Exercise concrete name collisions in the checker API. A word and a nominal
    type called "word" are distinct in the IR but have the same printed spelling. -/

private def marks (count : Nat) : String := String.mk (List.replicate count '\'')

private def generic (name : String) : CheckedProc :=
  CheckedProc.ofCode { (default : Proc) with name, params := ["T"], args := [{name := "value", ty := .var "T"}] } #[]

private def occupied (name : String) : CheckedProc :=
  CheckedProc.ofCode { (default : Proc) with name } #[]

private def exercise (root : String) (collisions : Nat) : Result Nat := do
  let base := root ++ "<word>"
  let existing := (List.range collisions).map fun n => occupied (base ++ marks n)
  let p : Checked := { (default : Checked) with procs := generic root :: existing }
  let source := p.procs.map (·.decl)
  let plain : ProcInstance := ⟨root,[]⟩
  let word : ProcInstance := ⟨root,[.word]⟩
  let nominal : ProcInstance := ⟨root,[.named "word" []]⟩
  let instances := [plain,word,nominal,word]
  let names := nameInstances p instances
  let wanted := [word,nominal,word].zip ((List.range 3).map fun n => base ++ marks (collisions+n))
  unless names == wanted do throw s!"wrong issued names at {collisions}"
  let (safe,visits,_) ← prepare p instances source
  for (inst,symbol) in wanted do
    let some found := safe.findProc? symbol | throw s!"missing {symbol}"
    unless found.decl.args[0]!.ty == inst.types[0]! do throw s!"incorrect selected slot at {symbol}"
  for original in existing do
    let some found := safe.findProc? original.decl.name | throw s!"lost {original.decl.name}"
    unless found.decl.args.isEmpty do throw s!"shadowed {original.decl.name}"
  let some first := names.lookup word | throw "missing first word"
  let some second := names.lookup nominal | throw "missing nominal"
  unless visits == [plain,⟨first,[]⟩,⟨second,[]⟩,⟨first,[]⟩] do throw "repeated key selected another body"
  return wanted.length + existing.length + visits.length

/-- A generic input becomes a shared borrow only at the concrete call. The
    caller and the issued body must see the same formal even across packages. -/
private def sharedBorrow : Result Unit := do
  let decl := { (generic "read").decl with args := [{name := "value", ty := .var "T", live := true}] }
  let p : Checked := {procs := [CheckedProc.ofCode decl #[]], records := []}
  let (safe, [visit], _) ← prepare p [⟨"read", [.ref .word]⟩] [decl] | throw "missing borrow instance"
  for q in safe.procs do
    let some formals := q.graph.calls[visit.name]? | throw "missing concrete callee"
    unless formals[0]?.any (·.sharedReference) do throw "concrete borrow treated as an ordinary write"

def main (args : List String) : IO UInt32 := do
  IO.ofExcept sharedBorrow
  let counts := args.filterMap String.toNat?
  let counts := if counts.isEmpty then [0,1,8,64,256] else counts
  let mut observations := 0
  for name in ["step","δ"] do
    for n in counts do
      match exercise name n with
      | .error msg => IO.eprintln msg; return 1
      | .ok seen => observations := observations+seen
  IO.println s!"{observations} issued-body, original-name and visit checks"
  return 0
