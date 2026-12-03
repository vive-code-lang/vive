-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

namespace Vive.Core

/-- The source chooses between a host owner, a borrowed host product,
    a C product or a variant before it issues the declaration. -/
structure Record.Form (r : Record) : Prop where
  owned : r.isHostOwned → r.cases.isEmpty
  view : r.isHostView → r.isHostOwned = false ∧ r.cases.isEmpty
  foreign : r.reprC → r.isHostOwned = false ∧ r.cases.isEmpty

def RecordForms (rs : List Record) := ∀ r ∈ rs, r.Form

theorem RecordForms.perm (forms : RecordForms rs) (same : List.Perm ts rs) : RecordForms ts :=
  fun r hit => forms r (same.subset hit)

end Vive.Core
