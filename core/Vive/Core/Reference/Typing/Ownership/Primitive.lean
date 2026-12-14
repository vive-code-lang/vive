-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Aggregate
import Vive.Core.Reference.Typing.Ownership.Collections
import Vive.Core.Reference.Typing.Ownership.Cursor
import Vive.Core.Reference.Typing.Ownership.Dense
import Vive.Core.Reference.Typing.Ownership.Host
import Vive.Core.Reference.Typing.Ownership.Objects
import Vive.Core.Reference.Typing.Ownership.Scalar
import Vive.Core.Reference.Typing.Ownership.Views

/-! Every ordinary primitive balances the active frame and the allocator.
    Destination instructions transfer assets between slots and the separate
    pool store. Their accounting includes that store. -/
namespace Vive.Core.Reference.Typed
open Typing Ownership

variable {r : Resources}

theorem Realizes.cost (forms : RecordForms g.records) (tags : WordTags g.records) (nominals : ∀ r ∈ g.records, Nominal g.records r)
    (st : Realizes g f s) (perm : Discards g) (dups : Duplicates g op) (types : HasOperands g op) (reads : Reads g f op)
    (local_ : ∀ a, op ≠ .destination a) (enough : Asset.capacity.frame s ≤ m.held) (ran : runOp policy s m op = .ok out) :
    Ownership.Step s m out := by
  cases op
  case destination => exact (local_ _ rfl).elim
  case scalar => exact st.scalar_cost dups types reads ran
  case object | lend | restore => exact st.object_cost perm dups types reads enough ran rfl
  case host => exact st.host_cost forms nominals types reads enough ran
  case pack | unpack | inject | caseOf => exact st.product_cost forms tags perm types reads rfl enough ran
  case init | sinit | sput | stake | put | take | smove | exchangeField | smoveWithin | srotate | reserve =>
    exact st.collection_cost perm types reads rfl ran
  case cellNew | cellTake | cellStorage | shrinkTo | swap | reverseRange | exchange => exact st.dense_cost perm types reads rfl enough ran
  case copyWithin | copyFromSlice | appendSlice | extendWithin => exact st.copy_cost dups types.1 reads ran rfl
  case compactOpen | compactClose | compactNext | compactNextBack | compactKeep | compactLast =>
    exact st.cursor_cost perm types reads rfl enough ran
  case borrow | borrowCell | openSlice | openSpan => exact st.view_cost types reads rfl enough ran
  all_goals first | exact st.simple_cost (d := g.caller) perm types reads rfl enough ran | cases ran

theorem Active.cost {op : Op} (h : Active p root n policy q input pc s) (typed : WellTyped p root n)
    (forms : RecordForms p.records) (tags : WordTags p.records) (site : q.code[pc]? = some (.step op y z))
    (mono : q.decl.params = []) (local_ : ∀ a, op ≠ .destination a)
    (enough : Asset.capacity.frame s ≤ m.held) (ran : runOp policy s m op = .ok out) : Ownership.Step s m out := by
  obtain ⟨types,reads⟩ := local_operands typed h.position.reached site
  have perm := discards typed (reachable_typed typed h.position.reached).1 mono
  have dups := duplicates typed h.position.reached site mono
  exact (h.physical.retire op).cost forms tags typed.fields perm dups types reads local_ enough ran

end Vive.Core.Reference.Typed
