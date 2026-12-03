-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Counted.Run

/-! A backwards jump proposes the loop head. The source reader
defines the two phase obligations and the validator checks both of
them, including the increment, captured limit and all carried names. -/
namespace Vive.Compiler.Correspondence.Marked.Counted
open Core Reference

structure Location where
  pc : Nat
  positions : Positions

def propose (q : CheckedProc) : Option Location := Id.run do
  for (ins,i) in q.code.zipIdx do
    let .jump pc := ins | continue
    if i ≤ pc then continue
    let some (.step (.cmp .lt (.reg index) (.reg endpoint)) ..) := q.code[pc]? | continue
    let first := q.decl.args.length
    return some ⟨pc,⟨index,endpoint,List.range' first (index-first)⟩⟩
  return none

/-- The homes into which the stored provider replies open must be
vacant at the start of each round. Locally constructed alternatives
carry their own known fields throughout the phase. -/
private def emptyFields (q : CheckedProc) : List Nat := Id.run do
  let mut injected : Std.HashSet Nat := {}
  for ins in q.code do
    if let .step (.inject dst ..) .. := ins then injected := injected.insert dst
  let mut slots := []
  for ins in q.code do
    if let .step (.caseOf src _ fields false) .. := ins then
      unless injected.contains src do slots := fields ++ slots
  return slots.eraseDups

structure Certificate (c : Expression.Source) (p : Checked) (q : CheckedProc) where
  location : Location
  empty : List Nat
  plan : Plan
  parsed : read c p.records location.positions = .ok plan
  checked : Validation p q location.pc empty plan

def certifyAt (c : Expression.Source) (p : Checked) (q : CheckedProc) (loc : Location) :
    Result (Certificate c p q) := do
  match parsed : read c p.records loc.positions with
  | .error why => throw why
  | .ok plan =>
    let empty := emptyFields q
    let init ← checkPhase (some p) q 0 (vacancies q) (some (.counted loc.pc empty plan.cursor true))
      (plan.initial.script.protocol plan.initial.ports 0)
    let cycle ← checkPhase (some p) q loc.pc empty (some (.counted loc.pc empty plan.cursor false))
      (plan.round.script.protocol plan.round.ports 0)
    return ⟨loc,empty,plan,parsed,⟨init.down,cycle.down⟩⟩

def certify (c : Expression.Source) (p : Checked) (q : CheckedProc) : Result (Certificate c p q) := do
  let some loc := propose q | throw "missing counted-loop head"
  certifyAt c p q loc

variable {policy : RunPolicy}

/-- Every reached request or return admits a partition into complete
source phases and the final observation, for any captured endpoint. -/
theorem Certificate.performs (cert : Certificate c p q) (arity : args.size = q.decl.args.length)
    (run : Observes p policy oracle q 0 (entrySlots q args) m h calls point n k) :
    Performs cert.plan point true (entrySlots q args) calls :=
  cert.checked.performs arity run

theorem Certificate.execution (cert : Certificate c p q) (arity : args.size = q.decl.args.length)
    (run : Provider.Execution p policy oracle (Machine.frame q args) [] m h (.returned ok out) n k) :
    ∃ calls, History p policy oracle q 0 (entrySlots q args) m h calls ok out n k ∧
      Performs cert.plan (.returned ok out) true (entrySlots q args) calls := by
  obtain ⟨calls,history⟩ := History.ofExecution run
  exact ⟨calls,history,cert.performs arity history⟩

end Vive.Compiler.Correspondence.Marked.Counted
