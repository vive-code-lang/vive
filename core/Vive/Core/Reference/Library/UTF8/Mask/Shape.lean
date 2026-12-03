-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Scan
import Vive.Core.Reference.Library.Bytes.Lanes.Model

/-! A lane is a continuation exactly when an earlier lead needs
    it. Each complete lead fits before the end and has a legal
    first continuation. These local facts imply a concatenation
    of complete scalar encodings in address order. -/
namespace Vive.Core.Reference.Library.UTF8.Mask

open Bytes.Lanes (lane stream)
def val (w : UInt64) (i : Nat) := (lane w i).toNat
def starts (w : UInt64) (i : Nat) := 192 ≤ val w i
def span (w : UInt64) (i : Nat) := width (val w i)
def demand (w : UInt64) (i : Nat) := 192 ≤ val w (i+1) ∨ 224 ≤ val w (i+2) ∨ 240 ≤ val w (i+3)
def boundary (w : UInt64) (n : Nat) := ∀ i, n ≤ i → starts w i → n+span w i ≤ i+1

structure Shape (w : UInt64) : Prop where
  needs : ∀ i<8, continuation (val w i) ↔ demand w i
  allowed : ∀ i<8, starts w i → lead (val w i)
  room : ∀ i<8, starts w i → span w i ≤ i+1
  second : ∀ i<8, starts w i → continuation (val w (i-1)) → first (val w i) (val w (i-1))

variable {w : UInt64} {n i j k : Nat}

private theorem needs (h : starts w i) (left : j < i) (right : i < j+span w i) : demand w j := by
  have n : span w i ≤ 4 := (length (fun _ => lane w i)).2
  have choices : i=j+1 ∨ i=j+2 ∨ i=j+3 := by omega
  rcases choices with rfl | rfl | rfl
  · exact .inl h
  · right; left
    unfold span width at right; split at right <;> first | omega | split at right <;> omega
  · right; right
    unfold span width at right; split at right <;> first | omega | split at right <;> first | omega | split at right <;> omega

private theorem prior (h : demand w j) : ∃ i, j<i ∧ starts w i ∧ i<j+span w i := by
  rcases h with a | a | a
  · refine ⟨j+1,by omega,a,?_⟩
    unfold span width; split <;> first | omega | split <;> first | omega | split <;> omega
  · refine ⟨j+2,by omega,by unfold starts; omega,?_⟩
    unfold span width; split <;> first | omega | split <;> first | omega | split <;> omega
  · refine ⟨j+3,by omega,by unfold starts; omega,?_⟩
    unfold span width; split <;> first | omega | split <;> first | omega | split <;> omega

theorem next_stream (w : UInt64) (n k : Nat) : next (stream w n) k = stream w (n-k) := by
  funext i; unfold next stream; congr 1; omega

private theorem enough (head : lead (val w i)) (n : 1<span w i) : starts w i := by
  rcases head with a | a
  · simp [span,width,a] at n
  · unfold starts; omega

private theorem begins (h : Shape w) (hi : i<8) (cur : boundary w (i+1)) : lead (val w i) := by
  by_cases a : val w i < 128
  · exact .inl a
  by_cases b : starts w i
  · exact h.allowed i hi b
  have c : continuation (val w i) := by unfold starts continuation at *; omega
  obtain ⟨j,lt,lead_,cross⟩ := prior ((h.needs i hi).mp c)
  have := cur j lt lead_; omega

private theorem scalar (h : Shape w) (hi : i<8) (cur : boundary w (i+1)) : Scalar (stream w (i+1)) (i+1) := by
  have b := begins h hi cur
  have fit : span w i ≤ i+1 := by
    by_cases t : 1<span w i
    · exact h.room _ hi (enough b t)
    · omega
  refine ⟨b,fit,?_⟩
  intro k pos lt
  change k<span w i at lt
  have lead_ := enough b (by omega)
  have next_ := needs lead_ (j := i-k) (by omega) (by omega)
  have cont := (h.needs _ (by omega)).mpr next_
  unfold validByte; split
  · rename_i one; subst k
    exact h.second _ hi lead_ cont
  · exact cont

private theorem advanced (t : Scalar (stream w (i+1)) (i+1)) (cur : boundary w (i+1)) :
    boundary w (i+1-span w i) := by
  intro j lo a
  have fit : span w i ≤ i+1 := t.fits
  by_cases top : j≥i+1
  · have := cur _ top a
    omega
  by_cases same : i=j
  · subst j; omega
  have lt : i-j < span w i := by omega
  have c := valid_cont (t.bytes (i-j) (by omega) lt)
  change continuation (val w (i-(i-j))) at c
  rw [show i-(i-j) = j by omega] at c
  unfold continuation starts at *; omega

theorem Shape.clean (h : Shape w) (hi : n≤8) (edge : boundary w n) : Clean (stream w n) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact .empty _
    | succ i =>
      have t := scalar h (by omega) edge
      refine .more t ?_
      rw [next_stream]
      exact ih _ (by have := length (stream w (i+1)); omega) (by omega) (advanced t edge)

theorem Shape.complete (h : Shape w) : Clean (Bytes.Lanes.bytes w) 8 := by
  apply h.clean (Nat.le_refl _)
  intro j hi a
  rw [starts,val,Bytes.Lanes.outside _ hi] at a
  contradiction

end Vive.Core.Reference.Library.UTF8.Mask
