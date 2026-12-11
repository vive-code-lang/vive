-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.WordBounds
import ViveProofs.Ownership.Termination.Size

/-!
# Reading guarded word updates from the reference machine

The scalar argument reader ties each compared operand to its
physical slot. A successful in-place write sets the same live
slot. A positive initialization also suffices when the target
is absent, since a missing counter cannot pass its next read.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

theorem Turn.primitive {op : Op} (step : Turn g q pc s dst t) (site : q.code[pc]? = some (.step op y n))
    (local_ : (op matches .call ..) = false) :
    ∃ policy mem out, runOp policy s mem op = .ok out ∧ dst = (if out.ok then y else n) ∧ t = out.slots := by
  cases step with
  | jump hit => rw [site] at hit; cases hit
  | refused hit _ | reply hit _ _ => cases Option.some.inj (site.symm.trans hit); contradiction
  | op hit ran =>
    cases Option.some.inj (site.symm.trans hit)
    exact ⟨_,_,_,ran,rfl,rfl⟩

namespace WordBounds

def number : Option Value → Nat
  | some (.word w) => w.toNat
  | _ => 1

abbrev get (slot : Nat) (s : Slots) := number s[slot]!

theorem size (u : Option Value) : number u < width := by
  unfold number
  split
  · exact UInt64.toNat_lt _
  · decide

theorem read {w : UInt64} (r : readArg s (.reg i) = .ok w) : i < s.size ∧ get i s = w.toNat := by
  obtain ⟨v,live,more⟩ := Result.bind_ok r
  have value := FrameOccupancy.Composition.source_slot live
  have hit : v = .word w := by cases v <;> cases more; rfl
  constructor
  · by_cases h : i < s.size
    · exact h
    · rw [getElem!_neg s i h] at value
      contradiction
  · simp only [get,value,hit,number]

def write (s : Slots) (i : Nat) (v : UInt64) := s.set! i (some (.word v))

theorem put (h : i < s.size) : get i (write s i v) = v.toNat := by
  simp [get,write,Array.set!_eq_setIfInBounds,getElem!_def,Array.getElem?_setIfInBounds_self,h,number]

theorem initiated (step : Turn g q pc s dst t) (site : q.code[pc]? = some (.step (.set i (.lit v)) y n)) (pos : 0 < v.toNat) :
    dst = y ∧ get i t > 0 := by
  obtain ⟨_,_,_,out,rfl,rfl⟩ := step.primitive site rfl
  cases Except.ok.inj out
  refine ⟨rfl,?_⟩
  change 0 < get i (write s i v)
  by_cases h : i < s.size
  · rwa [put h]
  · simp [get,write,Array.set!_eq_setIfInBounds,getElem!_def,Array.getElem?_setIfInBounds_self,h,number]

theorem compared (step : Turn g q pc s dst t) (site : q.code[pc]? = some (.step (.cmp cmp a b) y n)) :
    ∃ r v, readArg s a = .ok r ∧ readArg s b = .ok v ∧ dst = (if cmp.eval r v then y else n) ∧ t = s := by
  obtain ⟨_,_,_,out,rfl,rfl⟩ := step.primitive site rfl
  obtain ⟨r,h,more⟩ := Result.bind_ok out
  obtain ⟨v,k,done⟩ := Result.bind_ok more
  cases Except.ok.inj done
  exact ⟨r,v,h,k,rfl,rfl⟩

theorem updated (step : Turn g q pc s dst t) (site : q.code[pc]? = some (.step (.bin bin i (.reg i) b) y n)) :
    ∃ r v, readArg s (.reg i) = .ok r ∧ readArg s b = .ok v ∧ dst = y ∧ get i t = (bin.eval r v).toNat := by
  obtain ⟨_,_,_,out,rfl,rfl⟩ := step.primitive site rfl
  obtain ⟨r,h,more⟩ := Result.bind_ok out
  obtain ⟨v,k,done⟩ := Result.bind_ok more
  cases Except.ok.inj done
  exact ⟨r,v,h,k,rfl,put (read h).1⟩

def floorOp (i : Nat) (v : UInt64) : Op := .select .lt i (.reg i) (.lit v) (.lit v) (.reg i)

theorem raised (step : Turn g q pc s dst t) (site : q.code[pc]? = some (.step (floorOp i v) y n)) :
    dst = y ∧ get i t = max (get i s) v.toNat := by
  obtain ⟨_,_,_,out,rfl,rfl⟩ := step.primitive site rfl
  obtain ⟨r,h,more⟩ := Result.bind_ok out
  obtain ⟨top,k,done⟩ := Result.bind_ok more
  cases Except.ok.inj k
  obtain ⟨a,got,done⟩ := Result.bind_ok done
  cases Except.ok.inj done
  have ok := read h
  refine ⟨rfl,?_⟩
  change get i (write s i a) = max (get i s) v.toNat
  rw [put ok.1,ok.2]
  change readArg s (if decide (r < v) then .lit v else .reg i) = .ok a at got
  by_cases lim : r < v
  · simp only [lim,decide_true,↓reduceIte] at got
    cases Except.ok.inj got
    have := UInt64.lt_iff_toNat_lt.mp lim
    omega
  · simp only [lim,decide_false,Bool.false_eq_true,↓reduceIte] at got
    cases Except.ok.inj (h.symm.trans got)
    rw [UInt64.lt_iff_toNat_lt] at lim
    omega

end WordBounds

end ViveProofs.Ownership.Termination
