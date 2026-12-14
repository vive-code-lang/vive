-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Aggregate
import Vive.Core.Reference.Typing.Collections
import Vive.Core.Reference.Typing.Cursor
import Vive.Core.Reference.Typing.Dense
import Vive.Core.Reference.Typing.Views

namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (family)

theorem Realizes.transfer [Resources] (forms : RecordForms g.records) (tags : WordTags g.records)
    (st : Realizes g f s) (types : HasOperands g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out)
    (managed : family op matches .product | .collection | .dense | .cursor | .view) : Transfer g f s m op out := by
  cases kind : family op <;> rw [kind] at managed <;> try contradiction
  case product => exact st.product_step forms tags types reads ran kind
  case collection => exact st.collection_step types.1 reads ran kind
  case dense => exact st.dense_step types.1 reads ran kind
  case cursor => exact st.cursor_step types reads ran kind
  case view => exact st.view_step types reads ran kind

end Vive.Core.Reference.Typed
