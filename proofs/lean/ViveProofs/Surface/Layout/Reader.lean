-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Measure

/-! The production reader computes precisely the word count
    justified by a finite derivation. This includes uncached
    expansions while a type table is being constructed. -/
namespace ViveProofs.Surface.Layout
open Vive.Surface

private theorem present {get : Ty → Option Nat}
    (ih : ∀ t n, get t = some n → Measure e t n) (yes : (get t).isSome) : Measure e t ((get t).getD 0) :=
  ih _ _ ((Count.of_read _ _).mpr ⟨yes,rfl⟩)

theorem measured (ok : read? e ty = some n) : Measure e ty n := by
  refine ValueLayout.words?.partial_correctness _ _ _ (Measure e) ?_ _ _ ok
  intro get ih t n read
  cases t with
  | named id =>
    cases memo : e.layouts[id]? with
    | some shape =>
      simp [memo] at read
      exact read ▸ .known memo
    | none =>
      cases rec_ : e.records[id]? with
      | some fields =>
        simp only [memo,rec_,pure_bind] at read
        obtain ⟨kids,rfl⟩ := (Count.product get fields n).mp read
        exact .product memo rec_ _ (fun f mem => present ih (kids f mem))
      | none =>
        cases alt : e.sums[id]? with
        | none =>
          simp [memo,rec_,alt] at read
          exact read ▸ .scalar memo rec_ alt
        | some variants =>
          simp only [memo,rec_,alt,pure_bind] at read
          obtain ⟨k,got,eq⟩ := Option.bind_eq_some.mp read
          obtain ⟨kids,rfl⟩ := (Count.variants get variants k).mp got
          exact Option.some.inj eq ▸ .variant memo rec_ alt _ (fun v hm t ht => present ih (kids v hm t ht))
  | result a b =>
    obtain ⟨_,x,more⟩ := Option.bind_eq_some.mp read
    obtain ⟨_,y,eq⟩ := Option.bind_eq_some.mp more
    exact Option.some.inj eq ▸ .result (ih _ _ x) (ih _ _ y)
  | _ => exact Option.some.inj read ▸ .atom trivial

theorem Measure.read (m : Measure e t n) : read? e t = some n := by
  unfold read?
  induction m with
  | known slot => rw [ValueLayout.words?.eq_def]; simp [slot]
  | scalar plain simple unary => rw [ValueLayout.words?.eq_def]; simp [plain,simple,unary]
  | result _ _ ih ia => rw [ValueLayout.words?.eq_def]; simp [ih,ia]
  | product memo fs size _ ih =>
    rw [ValueLayout.words?.eq_def]
    simp only [memo,fs,pure_bind]
    exact Count.folded (· + ·) _ ih
  | variant memo rec_ arms size _ ih =>
    rw [ValueLayout.words?.eq_def]
    simp only [memo,rec_,arms,pure_bind]
    apply Option.bind_eq_some.mpr
    exact ⟨_,Count.folded max _ (fun v hm => Count.folded (· + ·) v.2 (ih v hm)),rfl⟩
  | @atom t plain =>
    rw [ValueLayout.words?.eq_def]
    cases t <;> simp [Atom] at plain ⊢

theorem measure_iff (e t n) : read? e t = some n ↔ Measure e t n := ⟨measured,Measure.read⟩

theorem Measure.width (h : Measure e t n) : e.width t = n := by
  change (read? e t).getD 0 = n
  rw [h.read]
  rfl

theorem Measure.unique (a : Measure e t n) (b : Measure e t m) : n = m := a.width.symm.trans b.width

end ViveProofs.Surface.Layout
