-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Transfer
import Vive.Core.Check.Flow
import Vive.Core.Check.JoinProof

/-! A join can preserve a partitioned home, discard scalar certainty
    or widen borrowed roots. It cannot create a new partition. -/
namespace Vive.Core.Check.Flow

private theorem ordinary_reader (h : Typing.reader s) : ordinary s := by
  cases s <;> first | rfl | contradiction

theorem join_cell (w : a.size = slots.size) (hit : joinLive slots a b = .ok merged) (i : Nat) :
    (merged.getD a)[i]! = a[i]! ∨ (a[i]! ≠ b[i]! ∧ ordinary (merged.getD a)[i]!) := by
  obtain ⟨size,_,each⟩ := joinLive_selected w hit
  by_cases inside : i < slots.size
  · have chosen := each i inside
    by_cases same : a[i]! = b[i]!
    · simp [Join.choose,same] at chosen
      exact .inl (chosen.symm.trans same.symm)
    rcases Join.new_choice chosen with equal | val | read
    · exact .inl equal
    · exact .inr ⟨same,by rw [val]; rfl⟩
    · exact .inr ⟨same,ordinary_reader read⟩
  left
  rw [getElem!_def,getElem!_def,getElem?_neg (merged.getD a) i (by omega),getElem?_neg a i (by omega)]

theorem Placed.join (valid : Placed c a) (w : a.size = slots.size) (hit : joinLive slots a b = .ok merged) :
    Placed c (merged.getD a) := by
  intro i
  rcases join_cell w hit i with same | change_
  · rw [same]; exact valid i
  exact .inl change_.2

theorem Edited.join (step : Edited c op a b) (w : a.size = slots.size) (hit : joinLive slots a b = .ok merged) :
    Edited c op a (merged.getD a) := by
  refine ⟨?_,(joinLive_selected w hit).1⟩
  intro i
  rcases join_cell w hit i with same | ⟨diff,plain⟩
  · exact .inl same
  obtain ⟨touch,_⟩ := (step.cell i).resolve_left (Ne.symm diff)
  exact .inr ⟨touch,.inl plain⟩

theorem located {d : Proc} {r : Result α} (h : d.atInstruction pc r = .ok x) : r = .ok x := by
  unfold Proc.atInstruction at h
  cases r <;> simp_all [Except.mapError]

/-- The outgoing refusal combines the callee's reported state
    with the preflight state when the call lends a window. -/
def Refusal (slots : Array Slot) (op : Op) (initial ordinary output : Live) : Prop :=
  match op with
  | .call _ _ _ (_ :: _) => ∃ merged, joinLive slots initial ordinary = .ok merged ∧ output = merged.getD initial
  | _ => output = ordinary

/-- Recover the exact ordinary transfer from the admission reader.
    The success state is used directly. -/
theorem transferred (ok : outcomes c pc state loans op = .ok (yes,no)) :
    ∃ ordinary,
      transfer c.scope pc (if c.loanStates then loans.roots.contains else fun _ => false) state op =
        .ok (yes,ordinary) ∧ Refusal c.slots op state ordinary no := by
  unfold outcomes at ok
  obtain ⟨_,_,next⟩ := Result.bind_ok ok
  obtain ⟨⟨a,b⟩,trans,rest⟩ := Result.bind_ok next
  have applied := located trans
  dsimp only at rest
  split at rest
  · obtain ⟨joined,hit,returned⟩ := Result.bind_ok rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj returned)
    have join := located hit
    cases merged : joinLive c.slots state b <;> simp [merged,Except.mapError] at join
    subst joined
    exact ⟨b,applied,_,merged,rfl⟩
  · rename_i excluded
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj rest)
    refine ⟨b,applied,?_⟩
    unfold Refusal
    split
    · exact (excluded _ _ _ _ _ rfl).elim
    · rfl

theorem outcomes_edits (width : s.size = c.slots.size)
    (step : outcomes c pc s loans op = .ok (a,b)) : Edited c.scope op s a ∧ Edited c.scope op s b := by
  obtain ⟨failure,done,refusal⟩ := transferred step
  obtain ⟨left,right⟩ := transfer_edits done
  refine ⟨left,?_⟩
  unfold Refusal at refusal
  split at refusal
  · obtain ⟨merge,hit,rfl⟩ := refusal
    exact right.join width hit
  rw [refusal]
  exact right

theorem outcomes_width (width : state.size = c.slots.size) (ok : outcomes c pc state loans op = .ok (yes,no)) :
    yes.size = c.slots.size ∧ no.size = c.slots.size := by
  obtain ⟨a,b⟩ := outcomes_edits width ok
  exact ⟨a.width.trans width,b.width.trans width⟩

end Vive.Core.Check.Flow
