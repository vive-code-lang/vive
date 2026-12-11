-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

namespace Vive.Core

/-- Substitute an ordered type tuple under one shared assignment. -/
abbrev TypeBindings.substTuple (types : List Ty) (bs : List (String × Ty)) :=
  types.map (·.subst bs)

@[inline] private def TypeBindings.specializeTuple (types : List Ty) (bs : List (String × Ty)) :=
  match bs with
  | [] => types
  | _ => substTuple types bs

@[csimp] private theorem TypeBindings.substTuple_eq : TypeBindings.substTuple = TypeBindings.specializeTuple := by
  funext types bs
  cases bs <;> simp [substTuple, specializeTuple, Ty.subst_empty]

end Vive.Core
