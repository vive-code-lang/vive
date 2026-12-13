-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Loans
import Vive.Core.Reference.ObjectCodec.Plain
import Vive.Core.Reference.ElementLoan
import Vive.Core.Typing.Objects

/-! The logical object decoder can refuse invalid encodings, indices or
    alignment. Reading the operands with their declared layouts succeeds. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def ObjectOperands (row : Facts) : ObjectOp Nat Arg → Prop
  | .restore root view extent elem edit =>
    returnsLoan row view root false ∧ (extent.element elem).plain ∧
      (extent = .slice → edit = false) ∧ ((extent matches .buffer _) → row[root]!.fits (.buffer elem))
  | .lend _ src extent elem =>
    row[src]!.present = some true ∧ (extent = .slice → row[src]!.fits (.slice elem)) ∧
      ((extent matches .buffer _) → row[src]!.fits (.buffer elem))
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
  cases op with
  | restore root view n elem edit =>
    obtain ⟨⟨value,after⟩,closed⟩ := seen.closeLoan (m := mem) ok.1
    cases edit
    · simp [runOp,objectOp,returnElements,closed,bind,Except.bind,pure,Except.pure]
    obtain ⟨v,read⟩ := seen.byteView ok.1.1
    by_cases external : v.external
    rotate_left
    · simp [runOp,objectOp,returnElements,closed,read,external,bind,Except.bind,pure,Except.pure]
    cases n with
    | slice => exact Bool.noConfusion (ok.2.2.1 rfl)
    | fixed len shape =>
      obtain ⟨_,decoded⟩ := ObjectCodec.array_items (s := shape.getD (.scalar elem)) (n := len) (data := mem.regions[v.region]!) (off := 0) ok.2.1
      simp [runOp,objectOp,returnElements,ElementLoan.restore,closed,read,external,decoded,bind,Except.bind,pure,Except.pure]
    | place shape =>
      obtain ⟨_,decoded⟩ := Option.isSome_iff_exists.mp
        (ObjectCodec.plain_decodes (s := shape) (data := mem.regions[v.region]!) (off := 0) ok.2.1)
      simp [runOp,objectOp,returnElements,ElementLoan.restore,closed,read,external,decoded,bind,Except.bind,pure,Except.pure]
    | buffer shape =>
      obtain ⟨_,held,shaped⟩ := seen.operand (ok.2.2.2 rfl)
      cases Except.ok.inj (held.symm.trans (ElementLoan.held closed))
      cases shaped with
      | @buffer xs _ _ items =>
        obtain ⟨_,decoded⟩ := ObjectCodec.array_items (s := shape) (n := xs.size) (data := mem.regions[v.region]!) (off := 0) ok.2.1
        simp [runOp,objectOp,returnElements,ElementLoan.restore,closed,read,external,decoded,bind,Except.bind,pure,Except.pure]
  | lend dst src extent elem =>
    cases extent with
    | fixed _ _ | place _ =>
      obtain ⟨_,value⟩ := seen.live ok.1
      simp [runOp,objectOp,lendElements,ElementLoan.payload,value,bind,Except.bind,pure,Except.pure]
    | slice =>
      obtain ⟨_,value,shape⟩ := seen.operand (ok.2.1 rfl)
      cases shape
      simp [runOp,objectOp,lendElements,ElementLoan.payload,value,bind,Except.bind,pure,Except.pure]
    | buffer _ =>
      obtain ⟨_,value,shape⟩ := seen.operand (ok.2.2 rfl)
      cases shape
      simp [runOp,objectOp,lendElements,ElementLoan.payload,value,bind,Except.bind,pure,Except.pure]
  | beginPrefix => exact ⟨_,rfl⟩
  | closePrefix | popPrefix =>
    obtain ⟨_,value⟩ := seen.arrayPrefix ok
    simp only [runOp,objectOp,value,bind,Except.bind]
    split <;> exact ⟨_,rfl⟩
  | pushPrefix =>
    obtain ⟨_,value⟩ := seen.arrayPrefix ok.1
    obtain ⟨_,item⟩ := seen.live ok.2
    simp only [runOp,objectOp,value,item,bind,Except.bind]
    split <;> exact ⟨_,rfl⟩
  | reborrow | openPrefix | fill =>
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
