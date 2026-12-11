-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Intervals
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
  Between start stop fun j => ∀ i ∈ back[j]?.getD [], accept i code[i]!

private theorem window_iff {start stop : Nat} {accept : Nat → Instr → Prop}
    (outside : ∀ i ins, (∀ j ∈ targets ins, ¬ (start < j ∧ j ≤ stop)) → accept i ins) :
    Window start stop accept code (incoming code) ↔ Certification.Every code accept := by
  constructor
  · intro h i ins site
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp site
    rw [←getElem!_pos code i bound]
    by_cases active : ∃ j ∈ targets code[i]!, start < j ∧ j ≤ stop
    · obtain ⟨j,target,lo,hi⟩ := active
      exact h j lo hi i (incoming_iff.mpr ⟨bound,target⟩)
    · exact outside i _ fun j target inside => active ⟨j,target,inside⟩
  · intro h j _ _ i edge
    have bound := (incoming_iff.mp edge).1
    rw [getElem!_pos code i bound]
    exact h (Array.getElem?_eq_getElem bound)

/-- Every admitted transfer has a known success footprint. Index the
    union once to test whether any transfer can change a saved slot. -/
private def transferWrites (s : Script) : Instr → List Nat
  | .step op .. => if transfer s op then (Range.writtenSlots true op).getD [] else []
  | _ => []

private theorem transfer_stable (t : transfer s op) :
    stable op (.reg k) = !((Range.writtenSlots true op).getD []).contains k := by
  unfold transfer at t
  split at t <;> first | contradiction | rfl

private theorem holds_reg (saved : r.saved = .reg k) :
    Holds r p ins ↔ k ∉ transferWrites p.script ins := by
  cases ins with
  | step op y n =>
    by_cases t : transfer p.script op = true
    · simp [Holds,transferWrites,t,saved,transfer_stable t,List.contains_iff_mem]
    · simp [Holds,transferWrites,t]
  | _ => simp [Holds,transferWrites]

private def affected (p : Order.Program) (q : CheckedProc) :=
  Std.HashSet.ofList (q.code.toList.flatMap (transferWrites p.script))

private theorem holds_iff (saved : r.saved = .reg k) :
    k ∉ affected p q ↔ ∀ ins ∈ q.code.toList, Holds r p ins := by
  simp [affected,holds_reg saved,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem]

structure Checks (p : Order.Program) (q : CheckedProc) where
  valid : (r : Lifetime) → Decidable (r.Valid p q.decl.slots.length)
  available : (r : Lifetime) → Decidable (r.Available p q)
  phases : (xs : Phases) → Decidable (xs.Valid p)

def Checks.prepare (p : Order.Program) (q : CheckedProc) : Checks p q :=
  let back := deferredIndex fun _ => incoming p.schedule.code
  let writes := deferredIndex fun _ => affected p q
  letI (r : Lifetime) : Decidable (Certification.Every p.schedule.code (fun i ins => r.Protects i ins .value)) :=
    decidable_of_iff (Window r.start r.stop (fun i ins => r.Protects i ins .value) p.schedule.code back.get)
      (window_iff fun _ _ h => protects h)
  let width := q.decl.slotCount
  letI (r : Lifetime) : Decidable (r.Valid p q.decl.slots.length) :=
    decidable_of_iff (r.Valid p width) (by rw [Proc.slots_length])
  letI (r : Lifetime) : Decidable (∀ ins ∈ q.code.toList, Holds r p ins) :=
    match key : r.saved with
    | .lit _ => isTrue (by intro ins _; cases ins <;> simp [Holds,key,stable])
    | .reg k => decidable_of_iff (k ∉ writes.get) (holds_iff key)
  letI (xs : Phases) : Decidable (xs.Safe p) :=
    decidable_of_iff (Window xs.start xs.stop xs.covers p.schedule.code back.get)
      (window_iff fun _ _ h => covers h)
  { valid := fun _ => inferInstance
    available := fun _ => inferInstance
    phases := fun _ => inferInstance }

end Vive.Compiler.Correspondence.Frame.Lifetime
