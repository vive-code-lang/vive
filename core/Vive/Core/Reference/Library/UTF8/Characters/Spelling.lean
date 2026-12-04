-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Views.Boundary

/-! A spelling records absolute byte endpoints and the decoded
    Unicode value of each scalar. It uniquely partitions a valid
    interval and can be exposed from either end. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

structure Letter where
  base : Nat
  width : Nat
  code : Nat
  deriving DecidableEq, Repr
def Letter.end_ (x : Letter) := x.base+x.width
def letter (f : Octets) (i : Nat) := Letter.mk i (size (next f i)) (codePoint (next f i))
structure Letter.valid (a : Letter) (f : Octets) : Prop where
  width : a.width=size (next f a.base)
  point : a.code=codePoint (next f a.base)
  scalar : Scalar (next f a.base) a.width
theorem valid_letter (s : Scalar (next f i) n) : (letter f i).valid f :=
  ⟨rfl,rfl,s.sized (Nat.le_refl _)⟩
theorem Letter.valid.exact {a : Letter} (h : a.valid f) : a=letter f a.base := by
  rcases a with ⟨i,w,c⟩
  have e := h.width
  have b := h.point
  change Letter.mk i w c=Letter.mk i (UTF8.size (next f i)) (codePoint (next f i))
  exact congr (congrArg (Letter.mk i) e) b
theorem Letter.valid.size {a : Letter} (h : a.valid f) : 0<a.width ∧ a.width≤4 := by
  rw [h.width]; exact UTF8.length _
theorem Letter.valid.unicode {a : Letter} (h : a.valid f) : UTF8.unicode a.code := h.point.symm ▸ h.scalar.unicode.1
theorem Letter.valid.lead {a : Letter} (h : a.valid f) : ¬continuation (f a.base).toNat := by
  have k := h.scalar.begins
  unfold UTF8.lead head next at k
  simp only [Nat.add_zero] at k; unfold continuation; omega
theorem Letter.valid.cont {a : Letter} (h : a.valid f) (z : 0<n) (t : n<a.width) : continuation (f (a.base+n)).toNat :=
  valid_cont (f:=next f a.base) (i:=n) (h.scalar.bytes n z (h.width ▸ t))

inductive Spells (f : Octets) : Nat → Nat → List Letter → Prop where
  | empty (i) : Spells f i i []
  | more (a : Letter) : a.valid f → Spells f a.end_ hi xs → Spells f a.base hi (a::xs)

theorem Spells.le (h : Spells f lo hi xs) : lo≤hi := by
  induction h with
  | empty => exact Nat.le_refl _
  | more a _ _ ih => unfold Letter.end_ at ih; omega
theorem spelling (f : Octets) (lo n) (h : Clean (next f lo) n) : ∃ xs,Spells f lo (lo+n) xs := by
  cases h with
  | empty => exact ⟨[],.empty _⟩
  | more s rest =>
    rw [next_more] at rest
    obtain ⟨xs,t⟩ := spelling f _ _ rest
    rw [Nat.add_assoc,Nat.add_sub_of_le s.fits] at t
    exact ⟨_,.more _ (valid_letter s) t⟩
termination_by n
decreasing_by have := s.positive; have := UTF8.length (next f lo); omega
theorem Spells.clean (h : Spells f lo hi xs) : Clean (next f lo) (hi-lo) := by
  induction h with
  | empty => simp; exact .empty _
  | more a s rest ih =>
    have b := rest.le
    unfold Letter.end_ at b ih
    apply Clean.more (s.scalar.sized (by rw [←s.width]; omega))
    rw [next_more,←s.width,Nat.sub_sub]; exact ih
theorem Spells.head (h : Spells f lo hi (x::xs)) : x.base=lo ∧ x.valid f ∧ Spells f x.end_ hi xs := by
  cases h with | more _ s rest => exact ⟨rfl,s,rest⟩
theorem Spells.nil (h : Spells f lo hi []) : lo=hi := by cases h; rfl
theorem Spells.exists_head (h : Spells f lo hi xs) (lt : lo<hi) :
    ∃ a as,xs=a::as ∧ a.base=lo ∧ a.valid f ∧ Spells f a.end_ hi as := by
  cases xs
  · have := h.nil; omega
  · exact ⟨_,_,rfl,h.head⟩
theorem Spells.unique (h : Spells f lo hi xs) (g : Spells f lo hi ys) : xs=ys := by
  induction h generalizing ys with
  | empty =>
    cases ys
    · rfl
    · obtain ⟨e,v,r⟩ := g.head; have := v.size; have := r.le; unfold Letter.end_ at this; omega
  | more a v rest ih =>
    have d := rest.le; have := v.size; unfold Letter.end_ at d
    obtain ⟨b,bs,rfl,s,t,r⟩ := g.exists_head (by omega)
    have eq : b=a := t.exact.trans (by rw [s,←v.exact])
    subst b
    exact congrArg _ (ih r)
theorem Spells.last (h : Spells f lo hi (xs++[a])) : Spells f lo a.base xs ∧ a.valid f ∧ a.end_=hi := by
  induction xs generalizing lo with
  | nil =>
    obtain ⟨rfl,v,tail⟩ := h.head
    exact ⟨.empty _,v,tail.nil⟩
  | cons x xs ih =>
    obtain ⟨rfl,v,tail⟩ := h.head
    obtain ⟨first,valid,eq⟩ := ih tail
    exact ⟨.more x v first,valid,eq⟩

end Vive.Core.Reference.Library.UTF8.Characters
