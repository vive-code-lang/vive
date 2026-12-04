-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Packets

/-! A forwarding helper returns its original words after a status
    selector, sometimes followed by an additional required field.
    The symbolic result restores the caller's argument terms. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Contracts
open Symbolic

def Restored (extra : Bool) (xs ws : Packet) :=
  ∃ tag rest, ws = tag :: (xs++rest) ∧ (extra → rest ≠ [])

def suffix (extra : Bool) : Form := if extra then .cons none .any else .any

def restores (extra : Bool) : Supplier where
  spec := Restored extra
  responses p := unit (.cons none (p.append (suffix extra)))
  covers := by
    rintro v shape xs ws input ⟨_,rest,rfl,h⟩
    have last : PacketForm.Fits v (suffix extra) rest := by
      cases extra
      · exact .any
      cases rest with
      | nil => exact (h rfl rfl).elim
      | cons _ _ => exact .cons Symbolic.Word.any .any
    exact Possible.unit (.cons Symbolic.Word.any (input.append last))

theorem fits_inputs (a : Packet) : PacketForm.Fits (lane a) (fromIndex 0 a.length .nil) a := by
  have h := Symbolic.readAll (ws := a) (v := lane a) (start := 0) (by intros; simp [lane, *]) .nil
  simpa using h

private def echo (v : Lexical.Inputs) (ws : Packet) :=
  case_ (Restored false [v 0]) (fun _ => False) ws

private def checkEcho : Certificate echo := fun b =>
  if hit : covers b.2 (fields [num 0,none,x 0] .any) then
    some ⟨by
      intro v ws _ ok
      have pat := project ok hit
      rw [shaped pat]
      exact ⟨_,_,rfl,by simp⟩⟩
  else none

def echo? (first body : Scalar) : Option (Cycle 1 (fun _ => True) first body (Restored false)) := do
  let init ← certify (fromIndex 0 1 .nil) first checkEcho
  return {
    invariant := fun _ _ => False
    rank := fun _ => 0
    begins := fun args size _ _ run seen => by
      rcases args with _|⟨a,_|_⟩ <;> simp at size
      exact init.down (fits_inputs [a]) run seen
    step := fun _ _ bad => bad.elim
  }

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
