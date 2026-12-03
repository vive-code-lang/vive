-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Writeback
import Vive.Compiler.Correspondence.Lexical.FrameTransfer

/-! Each native reply binds a fresh status word and one lane per
    formal. A logical role identifies the live words on the chosen
    exit. The caller restores its frame from these positions. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace HostFrame

def mode (f : HostFrame) (ok : Bool) : Option Row :=
  some (.fixed (boolWord ok) :: List.replicate f.formals.length Domain.word)

def success (r : Option Row) := (r.getD []).head?.any (·.lo == 1)

@[simp] theorem mode_ok : success (mode f ok) = ok := by cases ok <;> rfl

theorem mode_fits (f : HostFrame) (r : Effect) : fitsReply (f.mode r.ok) (some (f.packet r)) := by
  refine ⟨Domain.fixed_iff.mpr rfl,?_⟩
  simpa using raw_words (f.words r)

private def after (f : HostFrame) (s : State) (row : Option Row) : State :=
  let prior := s.reply [] [] row
  let bank := Bank.ofFn f.formals.length fun i =>
    if f.formals[i]!.live (success row) then Cell.word (.input (i+1)) else .vacant
  {prior with bank}

def continuation (f : HostFrame) (s : State) (args : List Nat) (yes no : Nat) (row : Option Row) :=
  Node.here (if success row then yes else no) (FrameTransfer.resume (s.reply [] [] row) args (after f s row))

theorem continued {s : State} (seen : s.Valid v slots width) (valid : typed f r)
    (ok : ∀ i ∈ args, i < width) (size : args.length = f.formals.length) :
    (continuation f s args y n (f.mode r.ok)).state.Valid (v.next (some (f.packet r)))
      (restoreArgs (moveArgs slots args) args r.slots) width := by
  have prior := seen.receive (f.mode_fits r)
  apply FrameTransfer.restored (t := after f s (f.mode r.ok)) ok prior prior.facts prior.measured
  intro j inside
  rw [size] at inside
  simp only [after,Bank.ofFn_at,inside,↓reduceIte,mode_ok]
  by_cases live : (f.formals[j]).live r.ok
  · have val := selected_word valid j inside live
    simp [inside,live,Cell.holds,val,Term.eval,Valuation.next,Valuation.prepend,Inputs.prepend,packet]
  · simp [inside,live,Cell.holds,selected_vacancy valid j inside live]

end HostFrame

end Vive.Compiler.Correspondence.Lexical
