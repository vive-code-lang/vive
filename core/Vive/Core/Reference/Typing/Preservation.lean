-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Active
import Vive.Core.Reference.Typing.Aggregate
import Vive.Core.Reference.Typing.Collections
import Vive.Core.Reference.Typing.Cursor
import Vive.Core.Reference.Typing.Dense
import Vive.Core.Reference.Typing.Destinations
import Vive.Core.Reference.Typing.Host
import Vive.Core.Reference.Typing.Scalar
import Vive.Core.Reference.Typing.Views

/-! Type preservation for actual Core expressions and reference
    activations. A typed frame realizes its declaration's physical
    layouts before and after every ordinary outcome. The frame-only
    prefix theorem requires concrete calls, representable variant tags
    and the absence of a reached arena finish. The per-instruction
    theorem accepts a typed arena payload at that instruction. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (Inputs)

section
variable {resources : Resources}

theorem Realizes.refused (st : Realizes g f s) (ran : runOp policy s m op = .ok out)
    (no : out.ok = false) : Realizes g (result g f op false) out.slots := by
  rw [runOp_refused ran no]
  unfold result updates
  split <;> first | exact st | cases ran

/-- Actual interpretation of every primitive preserves the typed frame.
    At pool finish the backing cells carry the declared element type. -/
theorem Realizes.step (forms : RecordForms g.records) (tags : WordTags g.records) (st : Realizes g f s)
    (types : HasOperands g op) (reads : Reads g f op) (store : Backing g s m op)
    (ran : runOp policy s m op = .ok out) (fresh : Fresh m op := by unfold Vive.Core.Reference.Typed.Fresh; intros; trivial)
    (mint : Mints g m op out.ok := by unfold Vive.Core.Reference.Typed.Mints; intros; trivial) :
    Realizes g (result g f op out.ok) out.slots := by
  cases pass : out.ok
  · exact st.refused ran pass
  cases op
  case destination => exact st.destination types.1 ran pass store mint
  case scalar => simpa only [pass] using st.scalar types reads ran
  case object | lend | restore => exact st.objects types.1 ran pass reads fresh rfl
  case host => exact st.hostSlots forms types.1 ran pass
  case pack | unpack | inject | caseOf =>
    exact (st.product_step forms tags types reads ran rfl).success pass
  case init | sinit | sput | stake | put | take | smove | exchangeField | smoveWithin | srotate | reserve =>
    exact (st.collection_step types.1 reads ran rfl).success pass
  case cellNew | cellTake | cellStorage | shrinkTo | swap | reverseRange | exchange =>
    exact (st.dense_step types.1 reads ran rfl).success pass
  case copyWithin | copyFromSlice | appendSlice | extendWithin => exact st.copies types.1 reads ran rfl
  case compactOpen | compactClose | compactNext | compactNextBack | compactKeep | compactLast =>
    exact (st.cursor_step types reads ran rfl).success pass
  case borrow | borrowCell | openSlice | openSpan =>
    exact (st.view_step types reads ran rfl).success pass
  all_goals first | exact st.simple types.1 reads ran pass rfl | cases ran

end

def NoPoolFinish (p : Checked) (root : String) (notes : Notes) :=
  ∀ {q pc d pool y z}, Reached p root notes q pc → q.code[pc]? ≠ some (.step (.destination (.finish d pool)) y z)

theorem preservation (forms : RecordForms p.records) (tags : WordTags p.records)
    (noFinish : NoPoolFinish p root notes) : Preservation p root notes := by
  intro q pc op y z reached fetch f s policy m out state types reads ran
  apply state.step forms tags types reads _ ran
  unfold Backing
  split
  · exact (noFinish reached fetch).elim
  · trivial

/-- The slot values on every ordinary finite prefix of a concrete
    activation realize the frame derived by the typing rules. -/
theorem prefix_typed (typed : WellTyped p root n) (dispatch : Dispatch p root n)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (noFinish : NoPoolFinish p root n) (lookup : p.findProc? root = some q) (inputs : Inputs p.records q.decl args)
    (supplied : Provider.Supplies p oracle (Reply p.records))
    (run : Provider.Prefix p policy oracle q args m host f stack mem state) :
    ∃ input, Active p root n policy f.proc input f.pc f.slots :=
  prefix_active typed dispatch concrete (preservation forms tags noFinish) lookup inputs supplied run

/-- A complete return on either edge carries exactly its declared
    parameters with their physical layout, including nested payloads. -/
theorem returns_typed (typed : WellTyped p root n) (dispatch : Dispatch p root n)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (noFinish : NoPoolFinish p root n) (lookup : p.findProc? root = some q) (inputs : Inputs p.records q.decl args)
    (supplied : Provider.Supplies p oracle (Reply p.records))
    (run : Provider.Execution p policy oracle (Machine.frame q args) [] m host (.returned ok slots) mem state) :
    Parameters p.records q.decl (q.decl.liveOnExit ok) slots := by
  obtain ⟨_, active, ret⟩ := return_active typed dispatch concrete (preservation forms tags noFinish) lookup inputs supplied run
  exact active.outputs typed ret

theorem reachable_typed (typed : WellTyped p root n) (dispatch : Dispatch p root n)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (noFinish : NoPoolFinish p root n) (lookup : p.findProc? root = some q) (inputs : Inputs p.records q.decl args)
    (run : Reachable p policy q args m proc pc slots) :
    ∃ input, Active p root n policy proc input pc slots := by
  obtain ⟨_, _, observed⟩ := Provider.Prefix.of_reachable (oracle := Provider.closed) (host := ()) run
  exact prefix_typed typed dispatch concrete forms tags noFinish lookup inputs (Provider.closed_supplies _ _) observed

theorem exec_typed (typed : WellTyped p root n) (dispatch : Dispatch p root n)
    (concrete : Instantiated p root n) (forms : RecordForms p.records) (tags : WordTags p.records)
    (noFinish : NoPoolFinish p root n) (lookup : p.findProc? root = some q) (inputs : Inputs p.records q.decl args)
    (run : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (.returned ok slots, mem)) :
    Parameters p.records q.decl (q.decl.liveOnExit ok) slots :=
  returns_typed typed dispatch concrete forms tags noFinish lookup inputs (Provider.closed_supplies _ _)
    (Provider.Execution.of_exec (host := ()) run)

end Vive.Core.Reference.Typed
