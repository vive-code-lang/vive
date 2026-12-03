-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Operands

/-! The logical object decoder can refuse invalid encodings, indices or
    alignment. Reading the operands with their declared layouts succeeds. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def ObjectOperands (row : Facts) : ObjectOp Nat Arg → Prop
  | .fill _ src _ => row[src]!.present = some true
  | .view _ src off count _ => row[src]!.fits .bytes ∧ WordOperand row off ∧ WordOperand row count
  | .read _ src index _ | .project _ src index _ => row[src]!.fits .bytes ∧ WordOperand row index
  | .write dst index src _ => row[dst]!.fits .bytes ∧ WordOperand row index ∧ row[src]!.present = some true

instance (row op) : Decidable (ObjectOperands row op) := by
  cases op <;> unfold ObjectOperands <;> infer_instance

theorem Matches.runsObject (seen : Matches rs args row slots) (ok : ObjectOperands row op) :
    ∃ outcome, runOp policy slots mem (.object op) = .ok outcome := by
  cases op with
  | fill =>
    obtain ⟨_,value⟩ := seen.live ok
    simp [runOp,objectOp,value,bind,Except.bind,pure,Except.pure]
  | view =>
    obtain ⟨_,view⟩ := seen.byteView ok.1
    obtain ⟨_,start⟩ := seen.word ok.2.1
    obtain ⟨_,len⟩ := seen.word ok.2.2
    simp only [runOp,objectOp,view,start,len,bind,Except.bind]
    repeat' first | exact ⟨_,rfl⟩ | split
  | read | project =>
    obtain ⟨_,view⟩ := seen.byteView ok.1
    obtain ⟨_,index⟩ := seen.word ok.2
    simp only [runOp,objectOp,view,index,bind,Except.bind,pure,Except.pure]
    repeat' first | exact ⟨_,rfl⟩ | split
  | write =>
    obtain ⟨_,view⟩ := seen.byteView ok.1
    obtain ⟨_,index⟩ := seen.word ok.2.1
    obtain ⟨_,value⟩ := seen.live ok.2.2
    simp only [runOp,objectOp,view,index,value,bind,Except.bind]
    split <;> exact ⟨_,rfl⟩

end Vive.Core.Reference.FrameOccupancy.Composition
