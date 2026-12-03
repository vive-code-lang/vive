-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Simple
import Vive.Core.Reference.Typing.Ownership.Uses
import Vive.Core.Reference.Typing.Scalar

/-! The scalar evaluator writes either a scalar or a payload licensed for duplication. -/

namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (layout Shaped chose source_slot)

variable {r : Resources}

private theorem integer_scalar {t : Ty} (domain : t.intDomain? = some k) : t.isScalar := by
  cases t <;> first | rfl | contradiction

theorem scalar_inert (types : Typing.Scalar g (g.ty d) expr) (dups : Duplicates g (.scalar d expr)) :
    Inert g.records (g.ty d) := by
  cases expr <;> simp only [Typing.Scalar] at types
  case copy | project => exact dups _ List.mem_cons_self
  case integer =>
    have kind := types.1
    split at kind
    · rw [kind.1]; exact inert_scalar rfl
    · exact inert_scalar (integer_scalar kind)
  all_goals first | rw [types.1]; exact inert_scalar rfl | rw [types]; exact inert_scalar rfl

theorem Realizes.scalar_cost (st : Realizes g f s) (dups : Duplicates g (.scalar d expr))
    (types : HasOperands g (.scalar d expr)) (reads : Reads g f (.scalar d expr))
    (run : runOp policy s m (.scalar d expr) = .ok out) : Ownership.Step s m out := by
  obtain ⟨v, computed, issued⟩ := Result.bind_ok run
  cases v <;> cases issued
  · exact unchanged _ _
  have clean := scalar_inert types.1 dups
  have shape := st.scalarValue types reads computed
  exact preserved fun a => a.replace (by simp only [st.unowned clean, Asset.some, clean.value a _ shape])

end Vive.Core.Reference.Typed
