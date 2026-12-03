-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Capacity.Allocation
import Vive.Core.Reference.Library.WordVector.Storage

/-! Normalize primitive capacity changes to a single write of the outcome
    owner, including no-op and refused updates to a live slot. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Capacity
open Adapter

private theorem overwrite (src : liveAt s i = .ok v) : s.setIfInBounds i (some v) = s := by
  have h : s[i]? = some (some v) := by
    unfold liveAt at src
    cases e : s[i]? with
    | none => rw [e] at src; contradiction
    | some x =>
      cases x with
      | none => rw [e] at src; contradiction
      | some a => rw [e] at src; cases src; rfl
  obtain ⟨bound,e⟩ := Array.getElem?_eq_some_iff.mp h
  simp [←e,Array.setIfInBounds,bound]

def Outcome.write (s : Slots) (i : Nat) (o : Outcome) : Reference.Effect :=
  ⟨o.ok,s.set! i (some o.vec.owner),o.mem⟩

variable {r : Request}

theorem reserve_op (src : liveAt s i = .ok r.vec.owner) (arg : readArg s a = .ok k) :
    runOp r.policy s r.mem (.reserve i a) = .ok ((expand r k.toNat).write s i) := by
  simp only [runOp,src,Buffer.owner,Value.growth,arg,bind,Except.bind,pure,Except.pure,expand]
  by_cases enough : k.toNat ≤ r.vec.cap
  · simp [enough,stay,Outcome.write,overwrite src]
  · simp only [enough,↓reduceIte]
    cases Reference.request r.policy r.mem (k.toNat-r.vec.cap) with
    | mk ok m =>
      cases ok
      · simp [Outcome.write,overwrite src]
      · rfl

theorem shrink_op (src : liveAt s i = .ok r.vec.owner) (arg : readArg s a = .ok k) :
    runOp r.policy s r.mem (.shrinkTo i a) = .ok ((shrink r k.toNat).write s i) := by
  have store : Buffer.Holds s i r.vec := .inl src
  simp only [runOp,store.capacity,Buffer.data_size,arg,bind,Except.bind,pure,Except.pure,shrink]
  by_cases enough : r.vec.cap ≤ max r.vec.len k.toNat
  · simp [enough,stay,Outcome.write,overwrite src]
  · simp only [enough,↓reduceIte]
    cases Reference.request r.policy r.mem (max r.vec.len k.toNat) with
    | mk ok m =>
      cases ok
      · simp [Outcome.write,overwrite src]
      · rfl

end Capacity

end Vive.Core.Reference.Library.WordVector
