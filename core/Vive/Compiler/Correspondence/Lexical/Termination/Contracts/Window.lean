-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.WindowSize
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Restore

/-! Verify the single recurrent segment of a packed reader against
    a clipped-room invariant and consumption contract. The proof
    checks every actual branch, including early completion and failure. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Contracts
open Symbolic
namespace Window

private def Live (room : UInt64) (ws : Packet) :=
  ∃ limit pos a b, ws = [limit,pos,a,room,b,room] ∧ Room room limit pos

private def rank (ys : Packet) := (lane ys 0).toNat - (lane ys 1).toNat

private def starts (v : Lexical.Inputs) := case_ (Consumption.Answer (v 1)) (Live (v 1))

private def limit := Stride.minimum (.input 1) (.lit 8)

private def first : Certificate starts := fun b =>
  if h : covers b.2 (fields [num 0,num 1,none,none,num 8] .any) ∧ Test.mk .atMost (.lit 8) (.input 1) ∈ b.1 then
    some ⟨by
      intro v ws path out
      have room : 8 ≤ (v 1).toNat := path _ h.2
      rw [shaped (project out h.1)]
      exact Consumption.Answer.read (n := 8) ⟨by decide,room,by simp⟩⟩
  else if h : covers b.2 (fields [num 1,some limit,num 0,none,x 1,none,x 1]) then
    some ⟨by
      intro v ws _ out
      rw [shaped (project out h)]
      exact ⟨limit.eval v,0,_,_,rfl,Stride.min_eval _ _,Nat.zero_le _⟩⟩
  else none

private def resumes (v : Lexical.Inputs) (ws : Packet) := Inside v →
  case_ (Consumption.Answer (v 3)) (fun ys => Live (v 3) ys ∧ rank ys < (v 0).toNat - (v 1).toNat) ws

private def advance : Certificate resumes := fun b => do
  let t ← b.2.cell 2
  let move ← grows b.1 t
  if h : covers b.2 (fields [num 1,x 0,some t,none,x 3,none,x 3]) then
    return ⟨by
      intro v ws path out inv
      have inc := move.down path inv
      rw [shaped (project out h)]
      refine ⟨⟨v 0,t.eval v,_,_,rfl,inv.1,inc.2⟩,?_⟩
      change (v 0).toNat - (t.eval v).toNat < _
      obtain ⟨_,_⟩ := inc
      omega⟩
  else none

private def release : Certificate resumes := fun b => do
  let t ← b.2.cell 4
  let done ← finish b.1 t
  if h : covers b.2 (fields [num 0,num 1,none,none,some t] .any) then
    return ⟨by
      intro v ws path out inv
      rw [shaped (project out h)]
      exact Consumption.Answer.read (done.down path inv)⟩
  else none

private def step : Certificate resumes := fun b =>
  if h : covers b.2 (fields [num 0,num 0] .any) then
    some ⟨by
      intro v ws _ out _
      rw [shaped (project out h)]
      exact Consumption.Answer.failed⟩
  else release b <|> advance b

private def header := fields [x 0,x 1,x 2,x 3,x 4,x 3]

private theorem shaped_live (u p a r b : UInt64) :
    PacketForm.Fits (lane [u,p,a,r,b]) header [u,p,a,r,b,r] := by
  repeat first | apply PacketForm.Fits.cons | exact Word.term rfl | exact .nil

def check (svc : Services) (init body : Scalar) : Option (Cycle 2 (law svc) init body Consumption.spec) := do
  let home ← validate svc (fromIndex 0 2 .nil) init (reachable first)
  let after_ ← validate svc header body (reachable step)
  return {
    invariant := fun args => Live (lane args 1)
    rank := rank
    begins := by
      rintro args len _ _ run ok
      obtain ⟨u,r,rfl⟩ := two len
      exact home.down (fits_inputs [u,r]) run ok
    step := by
      rintro args ws ⟨u,p,a,b,rfl,inv⟩ _ _ run ok
      exact after_.down (shaped_live u p a (lane args 1) b) run ok inv
  }

end Window

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
