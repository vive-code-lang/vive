-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Loans
import Vive.Core.Reference.ObjectCodec.Plain

/-! The logical object decoder can refuse invalid encodings, indices or
    alignment. Reading the operands with their declared layouts succeeds. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def ObjectOperands (row : Facts) : ObjectOp Nat Arg → Prop
  | .restore root view extent elem edit =>
    returnsLoan row view root false ∧ (ObjectShape.scalar elem).bytePlain ∧ (extent = .slice → edit = false)
  | .lend _ src extent elem => row[src]!.present = some true ∧ (extent = .slice → row[src]!.fits (.slice elem))
  | .fill _ src _ => row[src]!.present = some true
  | .view _ src off count _ => row[src]!.fits .bytes ∧ WordOperand row off ∧ WordOperand row count
  | .read _ src index _ | .project _ src index _ => row[src]!.fits .bytes ∧ WordOperand row index
  | .write dst index src _ => row[dst]!.fits .bytes ∧ WordOperand row index ∧ row[src]!.present = some true

instance (row op) : Decidable (ObjectOperands row op) := by
  cases op <;> unfold ObjectOperands <;> infer_instance

theorem Matches.runsObject (seen : Matches rs args row slots) (ok : ObjectOperands row op) :
    ∃ outcome, runOp policy slots mem (.object op) = .ok outcome := by
  cases op with
  | restore root view n elem edit =>
    obtain ⟨⟨value,after⟩,closed⟩ := seen.closeLoan (m := mem) ok.1
    cases edit
    · simp [runOp,objectOp,returnElements,closed,bind,Except.bind,pure,Except.pure]
    cases n with
    | slice => exact Bool.noConfusion (ok.2.2 rfl)
    | fixed len =>
      obtain ⟨v,read⟩ := seen.byteView ok.1.1
      obtain ⟨item,decoded⟩ := Option.isSome_iff_exists.mp
        (ObjectCodec.array_decodes (n := len) (data := mem.regions[v.region]!) (off := 0) ok.2.1)
      simp [runOp,objectOp,returnElements,closed,read,decoded,bind,Except.bind,pure,Except.pure]
  | lend dst src extent elem =>
    cases extent with
    | fixed _ =>
      obtain ⟨_,value⟩ := seen.live ok.1
      simp [runOp,objectOp,lendElements,ElementLoan.payload,value,bind,Except.bind,pure,Except.pure]
    | slice =>
      obtain ⟨_,value,shape⟩ := seen.operand (ok.2 rfl)
      cases shape
      simp [runOp,objectOp,lendElements,ElementLoan.payload,value,bind,Except.bind,pure,Except.pure]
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
