-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Window.Test

/-! The continuation path follows the probe’s byte order. Each
    requested byte is checked for availability before its value.
    The two conditional bounds depend on the current lead. -/
namespace Vive.Core.Reference.Library.UTF8.Window

open Adapter
inductive Move where
  | done | bad (step : Nat) | skip (n : Term)

def Sound (x : Current) : Move → Prop
  | .done => x.left=0
  | .bad k => 0<x.left ∧ probe x.f x.left=some k
  | .skip n => let k := (val x n).toNat; 0<k ∧ k≤8 ∧ Clean x.f (min x.left k)
def malformed (n : Nat) : Tree Move := .leaf (.bad n)

/-- The worker branches on insufficient room or an out-of-range byte. -/
private def inverted (t : Test) (yes no : Tree Move) : Tree Move := match t with
  | ⟨.lt,a,b⟩ => .branch (le b a) no yes
  | ⟨.le,a,b⟩ => .branch (lt b a) no yes
  | ⟨.eq,a,b⟩ => .branch (eq a b) yes no

private theorem reversed (x : Current) (t : Test) (yes no : Tree Move) :
    read x (inverted t yes no) = read x (.branch t yes no) := by
  obtain ⟨cmp,a,b⟩ := t
  cases cmp
  · rfl
  · change read x (.branch (le b a) no yes) = read x (.branch (lt a b) yes no)
    simp only [branch,lt_,le_]; split <;> split <;> first | rfl | omega
  · change read x (.branch (lt b a) no yes) = read x (.branch (le a b) yes no)
    simp only [branch,lt_,le_]; split <;> split <;> first | rfl | omega

def checks (width lo hi i : Nat) : Nat → Tree Move
  | 0 => .leaf (.skip (imm width))
  | k+1 => inverted (lt (imm i) left)
    (inverted (test i lo hi) (checks width lo hi (i+1) k) (malformed i)) (malformed 0)
def trail (width lo hi : Nat) := checks width lo hi 1 (width-1)
def resolve (w : Nat) : Option Nat → Move | none => .skip (imm w) | some i => .bad i

theorem evaluate (x : Current) (bound : i+k ≤ 4) :
    read x (checks w (low (head x.f)) (high (head x.f)) i k) = resolve w (inspect x.f x.left i k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have self := nat x (show i<2^64 by omega)
    simp only [checks,reversed,branch,lt_,self,remaining,tested,inspect]
    by_cases ok : i < x.left
    · simp only [ok,Nat.not_le.mpr ok,↓reduceIte]
      split
      · exact ih (by omega)
      · rfl
    · simp only [ok,Nat.le_of_not_gt ok,↓reduceIte]; rfl

theorem completed (s : Scalar f n) : Clean f (size f) := by
  refine .more (s.sized (Nat.le_refl _)) ?_
  rw [Nat.sub_self]; exact .empty _
theorem known (x : Current) (pos : 0<x.left) : Sound x (resolve (size x.f) (probe x.f x.left)) := by
  have h := length x.f
  cases a : probe x.f x.left
  · have ok := probe_valid.mp a
    simp only [resolve,Sound,nat x (show size x.f<2^64 by omega)]
    rw [Nat.min_eq_right ok.fits]
    exact ⟨h.1,by omega,completed ok⟩
  · exact ⟨pos,a⟩

theorem validatedTrail (x : Current) (pos : 0 < x.left) (h : lead (head x.f)) (w : width (head x.f)=n)
    (a : low (head x.f)=lo) (b : high (head x.f)=hi) : Sound x (read x (trail n lo hi)) := by
  have size_ : size x.f=n := w
  have test := length x.f
  have src := known x pos
  rw [probe,if_neg (Nat.ne_of_gt pos),if_pos h] at src
  rw [←size_,←a,←b,trail,evaluate x (by omega)]
  exact src

theorem refused (x : Current) (pos : 0 < x.left) (h : ¬lead (head x.f)) : Sound x (read x (malformed 1)) := by
  change 0<x.left ∧ probe x.f x.left=some 1
  exact ⟨pos,by simp [probe,h,Nat.ne_of_gt pos]⟩

def selectBound (a b lo hi otherwise : Nat) : Tree Nat :=
  .branch (eq leading (imm a)) (.leaf lo) (.branch (eq leading (imm b)) (.leaf hi) (.leaf otherwise))

def sizeOfLead : Tree Nat :=
  .branch (lt leading (imm 224)) (.leaf 2) (.branch (lt leading (imm 240)) (.leaf 3) (.leaf 4))

def restricted := sizeOfLead.bind fun w =>
  (selectBound 224 240 160 144 128).bind fun lo =>
  (selectBound 237 244 159 143 191).bind (trail w lo)

theorem bounds_ (x : Current) (ha : a<2^64) (hb : b<2^64) :
    read x (selectBound a b lo hi fallback) =
      if head x.f=a then lo else if head x.f=b then hi else fallback := by
  simp [selectBound,eq_,header,nat x ha,nat x hb]

theorem restricted_ (x : Current) (pos : 0<x.left) (lo : 194≤head x.f) (hi : head x.f≤244) :
    Sound x (read x restricted) := by
  have sized : read x sizeOfLead = width (head x.f) := by
    simp [sizeOfLead,lt_,header,nat x (n:=224) (by decide),nat x (n:=240) (by decide),
      width,show ¬head x.f<128 by omega]
  rw [restricted,bind,sized,bind,bounds_ x (by decide) (by decide),bind,bounds_ x (by decide) (by decide)]
  exact validatedTrail x pos (.inr ⟨lo,hi⟩) rfl rfl rfl

end Vive.Core.Reference.Library.UTF8.Window
