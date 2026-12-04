-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Restore

/-! A byte-prefix reader may copy a packed word directly or collect
    bytes until its cursor reaches the supplied end. The modular
    distance to the last active cursor decreases even on wrapping
    increments. Both exits restore the original scalar inputs. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Contracts
open Symbolic
namespace Prefix

private def past (v : Lexical.Inputs) (offset : Nat) := [v offset,v (offset+1),v (offset+2)]

private def Inv (args ws : Packet) := ∃ i j k end_, ws = i::j::k::end_::args ∧ args.length=3

private def distance (i end_ : UInt64) := (end_-i-1).toNat

private theorem advances (i end_ : UInt64) (h : (i+1).toNat ≠ end_.toNat) :
    distance (i+1) end_ < distance i end_ := by
  have := i.toNat_lt
  have := end_.toNat_lt
  simp [distance,UInt64.toNat_add,UInt64.toNat_sub] at h ⊢
  omega

private def cost (v : Lexical.Inputs) := distance (v 0) (v 3)

private def final (k : Nat) := fields [num 0,none,x k,x (k+1),x (k+2),none] .any

private theorem released {v : Lexical.Inputs} (h : PacketForm.Fits v (final k) ws) : case_ (Restored true (past v k)) post ws := by
  rw [shaped h]
  exact ⟨_,_::_,rfl,by simp⟩

private def begins (v : Lexical.Inputs) (ws : Packet) :=
  case_ (Restored true (past v 0)) (Inv (past v 0)) ws

private def init : Certificate begins := fun b =>
  if done : covers b.2 (final 0) then some ⟨fun _ h => released (project h done)⟩
  else if h : covers b.2 (fields [num 1,none,none,none,none,x 0,x 1,x 2]) then
    some ⟨by
      intro _ _ _ shape
      have fit := project shape h
      rw [shaped fit]
      exact ⟨_,_,_,_,rfl,rfl⟩⟩
  else none

private def plus := Term.bin .add (.input 0) (.lit 1)

private def resumes (v : Lexical.Inputs) (ws : Packet) :=
  case_ (Restored true (past v 4)) (fun ys => Inv (past v 4) ys ∧ cost (lane ys) < cost v) ws

private def step : Certificate resumes := fun b =>
  if done : covers b.2 (final 4) then some ⟨fun _ h => released (project h done)⟩
  else if h : covers b.2 (fields [num 1,some plus,none,none,x 3,x 4,x 5,x 6]) ∧ Test.mk .different plus (.input 3) ∈ b.1 then
    some ⟨by
      intro v _ path shape
      have diff : (v 0+1).toNat ≠ (v 3).toNat := path _ h.2
      have fit := project shape h.1
      rw [shaped fit]
      exact ⟨⟨_,_,_,_,rfl,rfl⟩,advances (v 0) (v 3) diff⟩⟩
  else none

def check (first body : Scalar) : Option (Cycle 3 (fun _ => True) first body (Restored true)) := do
  let begin_ ← certify (fromIndex 0 3 .nil) first init
  let next ← certify (fromIndex 0 7 .nil) body step
  return {
    invariant := Inv
    rank := fun ws => cost (lane ws)
    begins := by
      rintro args size _ _ run laws
      obtain ⟨a,b,c,rfl⟩ := three size
      exact begin_.down (fits_inputs [a,b,c]) run laws
    step := by
      rintro args ws ⟨i,j,k,n,rfl,len⟩ _ _ run laws
      obtain ⟨a,b,c,rfl⟩ := three len
      exact next.down (fits_inputs [i,j,k,n,a,b,c]) run laws
  }

end Prefix

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
