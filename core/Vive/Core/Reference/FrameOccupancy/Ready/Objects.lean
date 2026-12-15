-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Loans
import Vive.Core.Reference.ObjectCodec.Plain
import Vive.Core.Reference.ElementLoan
import Vive.Core.Typing.Objects

/-! The logical object decoder can refuse invalid encodings, indices or
    alignment. Reading the operands with their declared layouts succeeds. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def ObjectOperands (row : Facts) : ObjectOp Nat Arg → Prop
  | .beginPrefix .. => True
  | .reborrow _ src | .openPrefix _ src _ | .fill _ src _ => row[src]!.present = some true
  | .closePrefix _ src _ | .popPrefix src _ => (row[src]!.kind matches some (.arrayPrefix ..))
  | .pushPrefix src item _ => (row[src]!.kind matches some (.arrayPrefix ..)) ∧ row[item]!.present = some true
  | .view _ src off count _ => row[src]!.fits .bytes ∧ WordOperand row off ∧ WordOperand row count
  | .read _ src index _ | .project _ src index _ => row[src]!.fits .bytes ∧ WordOperand row index
  | .write dst index src _ => row[dst]!.fits .bytes ∧ WordOperand row index ∧ row[src]!.present = some true

instance (row op) : Decidable (ObjectOperands row op) := by
  cases op <;> unfold ObjectOperands <;> infer_instance

private theorem Matches.arrayPrefix (seen : Matches rs args row slots)
    (ok : row[i]!.kind matches some (.arrayPrefix ..)) : ∃ xs, liveAt slots i = .ok (.record xs) := by
  split at ok <;> try contradiction
  rename_i n t eq
  obtain ⟨_,read,typed⟩ := seen.operand (.inr eq)
  cases typed
  exact ⟨_,read⟩

theorem Matches.runsObject (seen : Matches rs args row slots) (ok : ObjectOperands row op) :
    ∃ outcome, runOp policy slots mem (.object op) = .ok outcome := by
  cases op
  case beginPrefix => exact ⟨_,rfl⟩
  case' closePrefix | popPrefix =>
    obtain ⟨_,value⟩ := seen.arrayPrefix ok
  case' pushPrefix =>
    obtain ⟨_,value⟩ := seen.arrayPrefix ok.1
    obtain ⟨_,item⟩ := seen.live ok.2
  case' reborrow | openPrefix | fill =>
    obtain ⟨_,value⟩ := seen.live ok
  case' view =>
    obtain ⟨_,view⟩ := seen.byteView ok.1
    obtain ⟨_,start⟩ := seen.word ok.2.1
    obtain ⟨_,len⟩ := seen.word ok.2.2
  case' read | project =>
    obtain ⟨_,view⟩ := seen.byteView ok.1
    obtain ⟨_,index⟩ := seen.word ok.2
  case' write =>
    obtain ⟨_,view⟩ := seen.byteView ok.1
    obtain ⟨_,index⟩ := seen.word ok.2.1
    obtain ⟨_,value⟩ := seen.live ok.2.2
  all_goals
    simp only [runOp,objectOp,Result.pure_ok,Result.ok_bind, *]
    repeat' first | exact ⟨_,rfl⟩ | split

end Vive.Core.Reference.FrameOccupancy.Composition
