-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Scalar

/-!
# Branching over a small set of possible bucket indices

For a known right mask the unsigned bitwise conjunction
is bounded by that mask, independently of the other
operand. A small mask lets the search enumerate every
possible resulting index without knowing the hashed key.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

def options (s : Store) (dst bound : Nat) := (List.range (bound+1)).map fun i => (true,s.set! dst (.word i.toUInt64))

def masked (s : Store) (dst : Nat) (a b : Arg) (bound : UInt64) (known : argument s b = some bound) :
    Primitive s (.bin .band dst a b) :=
  ⟨options s dst bound.toNat,by
    intro _ _ _ out fit raw
    obtain ⟨v,r,raw⟩ := Result.bind_ok raw
    obtain ⟨w,t,out⟩ := Result.bind_ok raw
    cases fit.known t known
    cases Except.ok.inj out
    let x := v &&& bound
    have limit : x.toNat ≤ bound.toNat := by simp only [x,UInt64.toNat_and]; exact Nat.and_le_right
    refine ⟨s.set! dst (.word x),?_,fit.set .word _⟩
    exact List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr (by omega),by simp⟩⟩

def masks : Reader
  | s,.bin .band i a b => do
    let ⟨k,h⟩ ← (argument s b).attach
    if k.toNat > 15 then return ← none
    return masked s i a b k h
  | _,_ => none

end ViveProofs.Ownership.Termination.Propagation
