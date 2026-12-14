-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Incoming.Execution
import Vive.C.Objects.Public.Invoke
import Vive.C.Objects.Public.Separation

namespace Vive.C.Objects.Incoming
open Machine (Bases)
open Public (Shape Arguments)

abbrev Header := Public.Wrapper
abbrev wrapper := Public.wrapper
abbrev exportCall (u : TranslationUnit) (name : String) (args : Arguments) (base : Bases) (heap : Memory)
    (fuel : Nat) (helpers := Views.Helpers.specified) (engine : Public.Engine := run) :=
  Public.run u name args base heap fuel helpers engine

def extent (ps : List Shape) (args : Arguments) (i : Nat) :=
  args[i]!.pointer.covers (Public.amount ps args i)

/-- The union of the public mutable input extents. No result
    staging or internal object belongs to this range. -/
def writes (ps : List Shape) (args : Arguments) (r k : Nat) :=
  ∃ i ty width align, ps[i]? = some (.span true ty width align) ∧ extent ps args i r k

theorem apart (h : Public.Admitted ps args base)
    (writer : ps[i]? = some (.span true w stride align)) (reader : ps[j]? = some (.span false t width alignment)) :
    ∀ r k, extent ps args i r k → ¬extent ps args j r k := by
  have has : Views.Region.view i true ∈ Public.regions ps := Public.member writer rfl
  have see : Views.Region.view j false ∈ Public.regions ps := Public.member reader rfl
  exact h.apart has see (by simp)

theorem protected_ (h : Public.Admitted ps args base) (slice : ps[j]? = some (.span false t w a))
    (pos : extent ps args j r k) : ¬writes ps args r k :=
  fun ⟨_i,_ty,_width,_align,writer,edit⟩ => apart h writer slice r k edit pos

end Vive.C.Objects.Incoming
