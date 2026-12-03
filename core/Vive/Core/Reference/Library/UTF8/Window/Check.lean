-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Window.Test

/-! The continuation path follows the probe’s byte order. Each
    requested byte is checked for availability before its value.
    The two conditional bounds depend on the current lead. -/
namespace Vive.Core.Reference.Library.UTF8.Window

open Adapter
inductive Move where
  | done | full | bad (step : Nat) | skip (n : Term)

def Sound (x : Current) : Move → Prop
  | .done => x.left=0
  | .full => x.left=8 ∧ Clean x.f 8
  | .bad k => 0<x.left ∧ probe x.f x.left=some k
  | .skip n => let k := (val x n).toNat; 0<k ∧ k≤x.left ∧ Clean x.f k
def malformed (n : Nat) : Tree Move := .leaf (.bad n)
def checks (width lo hi i : Nat) : Nat → Tree Move
  | 0 => .leaf (.skip (imm width))
  | k+1 => .branch (lt (imm i) left)
    (.branch (test i lo hi) (checks width lo hi (i+1) k) (malformed i)) (malformed 0)
def trail (width lo hi : Nat) := checks width lo hi 1 (width-1)
def resolve (w : Nat) : Option Nat → Move | none => .skip (imm w) | some i => .bad i

theorem evaluate (x : Current) (bound : i+k ≤ 4) :
    read x (checks w (low (head x.f)) (high (head x.f)) i k) = resolve w (inspect x.f x.left i k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have self := nat x (show i<2^64 by omega)
    simp only [checks,branch,lt_,self,remaining,tested,inspect]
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
    exact ⟨h.1,ok.fits,completed ok⟩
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

def restricted (n a b lower upper : Nat) :=
  let p : Tree Nat := .branch (eq leading (imm a)) (.leaf lower) (.leaf 128)
  let t : Tree Nat := .branch (eq leading (imm b)) (.leaf upper) (.leaf 191)
  p.bind fun lo => t.bind (trail n lo)
def triple := restricted 3 224 237 160 159
def quadruple := restricted 4 240 244 144 143

theorem ranges (x : Current) (ha : a<2^64) (hb : b<2^64) :
    read x (restricted n a b lo hi) =
      read x (trail n (if head x.f=a then lo else 128) (if head x.f=b then hi else 191)) := by
  simp [restricted,eq_,header,nat x ha,nat x hb]

theorem three (x : Current) (pos : 0<x.left) (lo : 224≤head x.f) (hi : head x.f<240) : Sound x (read x triple) := by
  rw [triple,ranges x (by decide) (by decide)]
  refine validatedTrail x pos (.inr ⟨by omega,by omega⟩) ?_ ?_ ?_
  · simp [width,hi,show ¬head x.f<128 by omega,show ¬head x.f<224 by omega]
  · simp [low,show head x.f≠240 by omega]
  · simp [high,show head x.f≠244 by omega]

theorem four (x : Current) (pos : 0<x.left) (lo : 240≤head x.f) (hi : head x.f≤244) : Sound x (read x quadruple) := by
  rw [quadruple,ranges x (by decide) (by decide)]
  refine validatedTrail x pos (.inr ⟨by omega,hi⟩) ?_ ?_ ?_
  · simp [width,show ¬head x.f<128 by omega,show ¬head x.f<224 by omega,show ¬head x.f<240 by omega]
  · simp [low,show head x.f≠224 by omega]
  · simp [high,show head x.f≠237 by omega]

end Vive.Core.Reference.Library.UTF8.Window
