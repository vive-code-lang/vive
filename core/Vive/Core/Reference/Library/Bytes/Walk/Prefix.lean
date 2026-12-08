-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Model

namespace Vive.Core.Reference.Library.Bytes.Walk

theorem Path.continued {p : Path} (h : p.continues) : p.writes := by cases p <;> first | rfl | contradiction

namespace Request
variable (r : Request)

private theorem find (total : i+n = r.count.val) :
    let j := r.boundary i n
    i ≤ j ∧ j ≤ r.count.val ∧ ¬(r.path j).continues ∧ ∀ k, i ≤ k → k < j → (r.path k).continues := by
  induction n generalizing i with
  | zero =>
    have end_ : r.path i = .done := by simp [path,(show i = r.count.val by omega)]
    simp only [boundary,end_]
    exact ⟨Nat.le_refl _,by omega,by decide,by omega⟩
  | succ n ih =>
    simp only [boundary]
    split
    · rename_i next
      obtain ⟨lo,hi,stop,steps⟩ := ih (i := i+1) (by omega)
      refine ⟨by omega,hi,stop,fun j lower upper => ?_⟩
      by_cases eq : j = i
      · rwa [eq]
      · exact steps j (by omega) upper
    · exact ⟨Nat.le_refl _,by omega,by assumption,by omega⟩

theorem stopped : r.completed ≤ r.count.val ∧ ¬r.reason.continues ∧ ∀ j < r.completed, (r.path j).continues := by
  obtain ⟨_,total,stop,steps⟩ := r.find (Nat.zero_add _)
  exact ⟨total,stop,fun j => steps j (Nat.zero_le j)⟩

theorem written_at (rule : (r.path i).writes) : i < r.count.val ∧ r.index i < r.view.length ∧ r.value (r.index i) ≤ 255 := by
  have f := r.facts i
  obtain ⟨loan,width⟩ := f.writes.mp rule
  obtain ⟨next,inside⟩ := f.lends.mp loan
  exact ⟨f.more.mp next,inside,width⟩

theorem earlier (i : Nat) (h : i < r.written) : (r.path i).writes := by
  by_cases lt : i < r.completed
  · exact Path.continued (r.stopped.2.2 i lt)
  simp only [written] at h
  split at h
  · have eq : i = r.completed := by omega
    rw [eq]
    assumption
  · omega

theorem available (le : i ≤ r.written) : i ≤ r.view.length - r.first.val := by
  cases i with
  | zero => omega
  | succ j =>
    have prior := r.written_at (r.earlier j (by omega))
    unfold index at prior
    omega

theorem bounds :
    r.completed ≤ r.written ∧ r.written ≤ r.borrowed ∧ r.borrowed ≤ r.count.val ∧
      r.borrowed ≤ r.view.length - r.first.val := by
  have completed := r.stopped.1
  have initial : r.completed ≤ r.written := Nat.le_add_right ..
  have fits := r.available initial
  have f : Facts r r.completed r.reason := r.facts r.completed
  refine ⟨initial,?_⟩
  by_cases loan : r.reason.lends
  · obtain ⟨next,inside⟩ := f.lends.mp loan
    have := f.more.mp next
    simp only [borrowed,loan,↓reduceIte,written]
    unfold index at inside
    split <;> omega
  · have no : ¬r.reason.writes := fun h => loan (f.writes.mp h).1
    simp [borrowed,written,loan,no,completed,fits]

theorem capacity (le : i ≤ r.completed) : r.index i < 64 := by
  have lo := r.first.isLt
  have len := r.extent
  have fit := r.available (Nat.le_trans le r.bounds.1)
  unfold index
  omega

theorem painted (n : Nat) (le : n ≤ r.written) : Edited r.view r.mem (r.paint n) (r.contents n) := by
  induction n with
  | zero =>
    apply (Edited.same ..).agrees
    intro j _
    simp only [contents,index,Nat.add_zero]; split <;> first | rfl | omega
  | succ n ih =>
    have live := (r.written_at (r.earlier n (by omega))).2.1
    apply ((ih (by omega)).write r.valid live _ r.external).agrees
    intro j _
    simp only [contents,index]
    by_cases eq : j = r.first.val+n
    · simp [eq]
    · simp only [eq,↓reduceIte]; split <;> split <;> first | rfl | omega

/-- At the next loan the byte still has its original value. -/
theorem untouched (i : Nat) (reached : i ≤ r.completed) (live : r.index i < r.view.length) :
    byte (r.paint i) r.view (r.index i) = byte r.mem r.view (r.index i) := by
  rw [(r.painted _ (Nat.le_trans reached r.bounds.1)).atIndex _ live]
  simp [contents]

/-- Exact contents of the final memory inside the view, with allocation
    state and bytes outside it preserved. -/
theorem edited : Edited r.view r.mem r.final (r.contents r.written) := r.painted _ (Nat.le_refl _)

end Request
end Vive.Core.Reference.Library.Bytes.Walk
