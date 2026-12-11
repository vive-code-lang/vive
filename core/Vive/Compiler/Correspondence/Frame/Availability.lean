-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lifetimes
import Vive.Core.Dependents.Closure

/-! A returned operand must survive every edge entering its lifetime,
    even a jump from outside the interval. Share the predecessor index
    and the list of physical storage transfers across all exits. -/
namespace Vive.Compiler.Correspondence.Frame.Lifetime
open Core Order

private def targets (ins : Instr) : List Nat :=
  (ins.mapEdges () fun _ _ => ()).map Prod.fst

private def incoming (code : Array Instr) :=
  Dependents.predecessors <| (List.range code.size).flatMap fun i =>
    (targets code[i]!).map fun j => (i,j)

private theorem incoming_iff :
    i ∈ (incoming code)[j]?.getD [] ↔ i < code.size ∧ j ∈ targets code[i]! := by
  simp [incoming,Dependents.predecessor_iff]

private theorem protects (h : ∀ j ∈ targets ins, during r j → Protects r i ins mode) :
    Protects r i ins mode := by
  cases ins with
  | jump j => exact fun a => h j (by simp [targets]) a a
  | step op y n =>
    intro active
    rcases active with a | b
    · exact h y (by simp [targets]) a (.inl a)
    · exact h n (by simp [targets]) b (.inr b)
  | _ => trivial

private abbrev Window (r : Lifetime) (code : Array Instr) (back : Std.HashMap Nat (List Nat)) (mode : Mode) :=
  ∀ j ∈ List.range' (r.start+1) (r.stop-r.start),
    ∀ i ∈ back[j]?.getD [], r.Protects i code[i]! mode

private theorem window_iff : Window r code (incoming code) mode ↔
    Certification.Every code (fun i ins => r.Protects i ins mode) := by
  constructor
  · intro h i ins site
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp site
    rw [←getElem!_pos code i bound]
    apply protects
    intro j target active
    exact h j (List.mem_range'_1.mpr (by unfold during at active; omega))
      i (incoming_iff.mpr ⟨bound,target⟩)
  · intro h j _ i edge
    have bound := (incoming_iff.mp edge).1
    rw [getElem!_pos code i bound]
    exact h (Array.getElem?_eq_getElem bound)

private def transfers (p : Order.Program) (q : CheckedProc) :=
  q.code.toList.filter fun
    | .step op .. => transfer p.script op
    | _ => false

private theorem holds_iff :
    (∀ ins ∈ transfers p q, Holds r p ins) ↔ ∀ ins ∈ q.code.toList, Holds r p ins := by
  constructor
  · intro h ins member
    cases ins with
    | step op y n => exact fun t => h _ (List.mem_filter.mpr ⟨member,t⟩) t
    | _ => trivial
  · exact fun h ins member => h ins (List.mem_filter.mp member).1

structure Checks (p : Order.Program) (q : CheckedProc) where
  available : (r : Lifetime) → Decidable (r.Available p q)

def Checks.prepare (p : Order.Program) (q : CheckedProc) : Checks p q :=
  let back := deferredIndex fun _ => incoming p.schedule.code
  let moves := deferredIndex fun _ => transfers p q
  letI (r : Lifetime) : Decidable (Certification.Every p.schedule.code (fun i ins => r.Protects i ins .value)) :=
    decidable_of_iff (Window r p.schedule.code back.get .value) window_iff
  letI (r : Lifetime) : Decidable (∀ ins ∈ q.code.toList, Holds r p ins) :=
    decidable_of_iff (∀ ins ∈ moves.get, Holds r p ins) holds_iff
  ⟨fun _ => inferInstance⟩

end Vive.Compiler.Correspondence.Frame.Lifetime
