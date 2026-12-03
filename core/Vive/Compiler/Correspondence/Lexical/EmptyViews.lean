-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Supply

/-! Two zero-length byte descriptors admit identical observations.
    Nested partitioning can give an empty child a different base
    while preserving every operation on that child. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

inductive Borrow.Equivalent : Borrow → Borrow → Prop where
  | same : Borrow.Equivalent a a
  | empty : a.length = 0 → b.length = 0 → Borrow.Equivalent (.bytes a) (.bytes b)

theorem Borrow.Equivalent.symm (h : Borrow.Equivalent a b) : Borrow.Equivalent b a := by cases h with | same => exact .same | empty x y => exact .empty y x
theorem Borrow.Equivalent.medium (h : Borrow.Equivalent a b) : a.medium = b.medium := by cases h <;> rfl

private theorem no_bytes {b : ByteView} (h : b.length = 0) : readPacked b m i k = none := by
  have pos : 0 < k.bytes := by cases k <;> decide
  unfold readPacked
  split <;> first | rfl | omega

theorem Borrow.Equivalent.project (h : Borrow.Equivalent a b) (ok : a.slice first count = some child) :
    ∃ d, b.slice first count = some d ∧ Borrow.Equivalent child d := by
  cases h with
  | same => exact ⟨_,ok,.same⟩
  | @empty x y hx hy =>
    simp only [Borrow.slice] at ok
    unfold ByteView.window at ok
    split at ok
    · cases ok
    · have a : first = 0 := by omega
      have b : count = 0 := by omega
      subst first; subst count
      cases ok
      refine ⟨.bytes {y with length := 0},?_,.empty rfl rfl⟩
      simp [Borrow.slice,ByteView.window]

theorem Borrow.Equivalent.between (h : Borrow.Equivalent a b) (ok : a.between lo hi = some child) :
    ∃ d, b.between lo hi = some d ∧ Borrow.Equivalent child d := by
  obtain ⟨ord,hit⟩ := Borrow.between_iff.mp ok
  obtain ⟨d,sel,e⟩ := h.project hit
  exact ⟨d,Borrow.between_iff.mpr ⟨ord,sel⟩,e⟩

theorem Borrow.Equivalent.access (h : Borrow.Equivalent a b) (op : Access) : op.apply a m args = op.apply b m args := by
  induction op generalizing a b args
  case within kind ih =>
    rcases args with _|⟨lo,_|⟨hi,args⟩⟩ <;> try rfl
    cases first : a.between lo hi with
    | some c =>
      obtain ⟨d,second,eq⟩ := h.between first
      simp [Access.apply,first,second,ih eq]
    | none =>
      cases second : b.between lo hi with
      | none => simp [Access.apply,first,second]
      | some d =>
        obtain ⟨_,here,_⟩ := h.symm.between second
        rw [first] at here
        cases here
  all_goals cases h with
  | same => rfl
  | empty x y =>
    rcases args with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> try rfl
    all_goals simp [Access.apply,Borrow.size,x,y,no_bytes x,no_bytes y,writeByte]

def Roots.relates (a b : Roots) := ∀ n x, a n = some x → ∃ y, b n = some y ∧ Borrow.Equivalent x y

theorem Roots.loan {l : Loan} (env : Roots.relates a b) (use_ : l.take a ws = some (child,tail)) :
    ∃ d, l.take b ws = some (d,tail) ∧ Borrow.Equivalent child d := by
  cases k : a l.name with
  | none => simp [Loan.take,k] at use_
  | some x =>
    obtain ⟨y,v,h⟩ := env _ x k
    cases w : l.window with
    | false =>
      simp [Loan.take,k,w] at use_
      obtain ⟨rfl,rfl⟩ := use_
      exact ⟨y,by simp [Loan.take,v,w],h⟩
    | true =>
      rcases ws with _|⟨lo,_|⟨hi,vs⟩⟩ <;> simp only [Loan.take,k,w,↓reduceIte,bind,Option.bind] at use_
      · cases use_
      · cases use_
      by_cases ord : lo.toNat > hi.toNat
      · simp [ord] at use_
      rw [if_neg ord] at use_
      cases sel : x.slice lo.toNat (hi.toNat-lo.toNat) <;> simp [sel] at use_
      obtain ⟨rfl,rfl⟩ := use_
      obtain ⟨new,view,related⟩ := h.project sel
      exact ⟨new,by simp [Loan.take,v,w,ord,view],related⟩

namespace Borrowed

inductive EquivalentArgs : Actuals → Actuals → Prop where
  | nil : EquivalentArgs [] []
  | word (r : EquivalentArgs xs ys) : EquivalentArgs (.word w::xs) (.word w::ys)
  | view (h : Borrow.Equivalent a b) (r : EquivalentArgs xs ys) : EquivalentArgs (.view a::xs) (.view b::ys)

theorem EquivalentArgs.refl (xs : Actuals) : EquivalentArgs xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => cases x <;> first | exact .word ih | exact .view .same ih

theorem EquivalentArgs.symm (h : EquivalentArgs xs ys) : EquivalentArgs ys xs := by
  induction h with
  | nil => exact .nil
  | word _ ih => exact .word ih
  | view a _ ih => exact .view a.symm ih

theorem EquivalentArgs.onlyWords {ws : Packet} (h : EquivalentArgs (ws.map Actual.word) ys) : ys = ws.map Actual.word := by
  induction ws generalizing ys with
  | nil => cases h; rfl
  | cons w _ ih => cases h with | word r => exact congrArg (List.cons _) (ih r)

end Borrowed

end Vive.Compiler.Correspondence.Lexical
