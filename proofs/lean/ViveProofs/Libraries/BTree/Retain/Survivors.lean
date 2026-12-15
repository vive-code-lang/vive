-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Selection

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain

/-- Keep original keys and sparse addresses, in their original order.
    A survivor's payload is the value chosen for its original rank. -/
def survivors (v : Arena) (f : Choice) : Store :=
  let r := rank f v.n
  let h := Selection.exact_ f v.n
  let u := scan v f v.n
  let p := Prefix.scanned v f (Nat.le_refl v.n)
  { projection := v.projection
    n := kept f v.n
    cells := u.cells
    slot := fun j => v.slot (r j)
    key := fun j => v.key (r j)
    value := fun j => (f (r j)).getD (v.value (r j))
    width := p.width.symm ▸ v.width
    length := p.width.symm ▸ Nat.le_trans h.count v.length
    unique := by
      intro i j a b eq
      exact h.unique a b (v.unique _ _ (h.live i a).1 (h.live j b).1 eq)
    resident := by
      intro i low
      obtain ⟨inside,selected⟩ := h.live i low
      have found := p.here _ inside
      cases val : f (r i) with
      | none => exact (by simp [r,val] at selected)
      | some x => simpa [r,binding,inside,val] using found
    complete := by
      intro j live
      have old : ∃ i, i < v.n ∧ v.slot i = j := by
        by_cases had : ∃ i, i < v.n ∧ v.slot i = j
        · exact had
        have outside : ∀ i, i < v.n → v.slot i ≠ j := fun i low eq => had ⟨i,low,eq⟩
        exact v.complete j (by rw [←p.other j outside]; exact live)
      obtain ⟨i,low,rfl⟩ := old
      have take : (f i).isSome := by
        change (scan v f v.n).cells[v.slot i]?.join.isSome at live
        rw [p.here i low] at live
        simpa [binding,low] using live
      obtain ⟨j,bound,eq⟩ := h.covers i low take
      exact ⟨j,bound,by simp [r,eq]⟩
    valid := fun i low => v.valid _ (h.live i low).1
    ordered := fun i j lt low => v.ordered _ _ (h.before i j lt low) (h.live j low).1 }

theorem survivors_count (v : Arena) (f : Choice) : (survivors v f).n = (scan v f v.n).n := by
  have := (Prefix.scanned v f (Nat.le_refl v.n)).count
  change kept f v.n = _
  omega

theorem preserved (v : Arena) (f : Choice) (k : Nat) (no : (scan v f k).removed = 0) :
    kept f k = k ∧ ∀ j, j < k → rank f k j = j := by
  induction k with
  | zero => simp [kept]
  | succ k ih =>
    cases eq : f k with
    | none => simp [scan,eq,State.decide,State.take] at no
    | some val =>
      have old : (scan v f k).removed = 0 := by simpa [scan,eq,State.decide,State.save,State.keep] using no
      obtain ⟨size,same⟩ := ih old
      refine ⟨by simp [kept,eq,size],?_⟩
      intro j lt
      rw [rank,size]
      split
      · exact same j (by omega)
      · omega

end Retain

end ViveProofs.Libraries.BTree
