-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lifetimes
import Vive.Compiler.Correspondence.Phases
import Vive.Core.Dependents.Closure

/-! A returned operand must survive every edge entering its lifetime,
    even a jump from outside the interval. Evaluation phases and
    operand lifetimes use the same incoming edges. -/
namespace Vive.Compiler.Correspondence.Frame.Lifetime
open Core Order

private def targets : Instr → List Nat
  | .jump j => [j]
  | .step _ y n => if y = n then [y] else [y,n]
  | _ => []

private def incoming (code : Array Instr) :=
  Dependents.predecessors <| (List.range code.size).flatMap fun i =>
    (targets code[i]!).map fun j => (i,j)

private theorem incoming_iff :
    i ∈ (incoming code)[j]?.getD [] ↔ i < code.size ∧ j ∈ targets code[i]! := by
  simp [incoming,Dependents.predecessor_iff]

private theorem step_targets : j ∈ targets (.step op y n) ↔ j = y ∨ j = n := by
  by_cases same : y = n <;> simp [targets,same]

private theorem protects (h : ∀ j ∈ targets ins, ¬ during r j) :
    Protects r i ins mode := by
  cases ins with
  | jump j => exact fun a => (h j (by simp [targets]) a).elim
  | step op y n =>
    exact fun a => (a.elim (h y (by simp [step_targets])) (h n (by simp [step_targets]))).elim
  | _ => trivial

private theorem covers {xs : Phases} (h : ∀ j ∈ targets ins, ¬ (xs.start < j ∧ j ≤ xs.stop)) :
    xs.covers i ins := by
  have safe j (yes : j ∈ targets ins) : xs.Keeps i j := fun lo hi => (h j yes ⟨lo,hi⟩).elim
  cases ins with
  | jump j => exact safe j (by simp [targets])
  | step op y n => exact ⟨safe y (by simp [step_targets]),safe n (by simp [step_targets])⟩
  | _ => trivial

private abbrev Window (start stop : Nat) (accept : Nat → Instr → Prop)
    (code : Array Instr) (back : Std.HashMap Nat (List Nat)) :=
  ∀ j ∈ List.range' (start+1) (stop-start), ∀ i ∈ back[j]?.getD [], accept i code[i]!

private theorem window_iff {start stop : Nat} {accept : Nat → Instr → Prop}
    (outside : ∀ i ins, (∀ j ∈ targets ins, ¬ (start < j ∧ j ≤ stop)) → accept i ins) :
    Window start stop accept code (incoming code) ↔ Certification.Every code accept := by
  constructor
  · intro h i ins site
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp site
    rw [←getElem!_pos code i bound]
    by_cases active : ∃ j ∈ targets code[i]!, start < j ∧ j ≤ stop
    · obtain ⟨j,target,lo,hi⟩ := active
      exact h j (List.mem_range'_1.mpr (by omega)) i (incoming_iff.mpr ⟨bound,target⟩)
    · exact outside i _ fun j target inside => active ⟨j,target,inside⟩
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
  phases : (xs : Phases) → Decidable (xs.Valid p)

def Checks.prepare (p : Order.Program) (q : CheckedProc) : Checks p q :=
  let back := deferredIndex fun _ => incoming p.schedule.code
  let moves := deferredIndex fun _ => transfers p q
  letI (r : Lifetime) : Decidable (Certification.Every p.schedule.code (fun i ins => r.Protects i ins .value)) :=
    decidable_of_iff (Window r.start r.stop (fun i ins => r.Protects i ins .value) p.schedule.code back.get)
      (window_iff fun _ _ h => protects h)
  letI (r : Lifetime) : Decidable (∀ ins ∈ q.code.toList, Holds r p ins) :=
    decidable_of_iff (∀ ins ∈ moves.get, Holds r p ins) holds_iff
  letI (xs : Phases) : Decidable (xs.Safe p) :=
    decidable_of_iff (Window xs.start xs.stop xs.covers p.schedule.code back.get)
      (window_iff fun _ _ h => covers h)
  ⟨fun _ => inferInstance,fun _ => inferInstance⟩

end Vive.Compiler.Correspondence.Frame.Lifetime
