-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Projection

/-! Absolute code indices for the groups emitted in input PC order. -/
namespace ViveProofs.Diagnostics.Sites

def produced (entry : List α) (step : Nat → List α) (n : Nat) := entry ++ (List.range n).flatMap step

def offset (entry : List α) (step : Nat → List α) (pc : Nat) := (produced entry step pc).length

def At (entry : List α) (step : Nat → List α) (pc index : Nat) (item : α) :=
  offset entry step pc ≤ index ∧ (step pc)[index - offset entry step pc]? = some item

theorem attached {xs : List α} {f : α → List β} : xs.attach.flatMap (fun i => f i.1) = xs.flatMap f := by
  simp [List.flatMap]

theorem produced_next (entry : List α) (step : Nat → List α) n :
    produced entry step (n+1) = produced entry step n ++ step n := by
  simp [produced,List.range_succ]

theorem offset_mono {entry : List α} {step : Nat → List α} (h : i ≤ j) :
    offset entry step i ≤ offset entry step j := by
  induction j with
  | zero => cases Nat.eq_zero_of_le_zero h; exact .refl
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i; exact .refl
    have le := ih (by omega)
    unfold offset
    rw [produced_next,List.length_append]
    exact Nat.le_trans le (Nat.le_add_right ..)

theorem At.inside (at_ : At entry step pc index item) : index < offset entry step (pc+1) := by
  have bound := (List.getElem?_eq_some_iff.mp at_.2).1
  have prior := at_.1
  change index < (produced _ _ _).length
  rw [produced_next,List.length_append]
  change index < offset entry step pc + (step pc).length
  omega

/-- A generated index belongs to a unique source operation, including
    when several consecutive operations have the same source location. -/
theorem At.unique (a : At entry step i idx left) (b : At entry step j idx right) : i = j := by
  by_cases h : i < j
  · have top := a.inside
    have bot := b.1
    have order : offset entry step (i+1) ≤ offset entry step j := offset_mono (by omega)
    omega
  by_cases h' : j < i
  · have top := b.inside
    have bot := a.1
    have order : offset entry step (j+1) ≤ offset entry step i := offset_mono (by omega)
    omega
  omega

theorem source {entry : List α} {step : Nat → List α} {i : Nat} (hit : (produced entry step n)[i]? = some x) :
    entry[i]? = some x ∨ ∃ pc < n, At entry step pc i x := by
  induction n with
  | zero => exact .inl (by simpa [produced] using hit)
  | succ n ih =>
    rw [produced_next] at hit
    by_cases before : i < (produced entry step n).length
    · rw [List.getElem?_append_left before] at hit
      rcases ih hit with old|⟨pc,less,where_⟩
      · exact .inl old
      · exact .inr ⟨pc,by omega,where_⟩
    · have later := Nat.le_of_not_gt before
      rw [List.getElem?_append_right later] at hit
      exact .inr ⟨n,by omega,later,hit⟩

theorem At.output (hit : At entry step pc index item) (bound : pc < n) :
    (produced entry step n)[index]? = some item := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [produced_next]
    by_cases eq : pc = n
    · subst pc
      rw [List.getElem?_append_right hit.1]
      exact hit.2
    have inside : pc < n := by omega
    have seen := ih inside
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp seen).1]
    exact seen

end ViveProofs.Diagnostics.Sites
