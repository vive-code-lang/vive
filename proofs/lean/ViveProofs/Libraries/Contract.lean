-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Entry

/-! Parameter modes and qualified nominal types for resource libraries. -/
namespace ViveProofs.Libraries
open Vive.Surface (ParamMode Ty)

local instance : DecidableEq ParamMode := fun x y => by
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

structure Contract where
  parameters : List (ParamMode × Ty)
  result : Ty

def Entry.modes (e : Entry s root) : List ParamMode :=
  match e.source.fn.decl.value with
  | .function f => f.params.toList.map (·.mode)
  | _ => []

def Contract.matches (d : Contract) (e : Entry s root) :=
  e.modes = d.parameters.map Prod.fst ∧
  e.source.fn.params.toList.map Prod.snd = d.parameters.map Prod.snd ∧
  e.source.fn.result = d.result
instance (d : Contract) (e : Entry s root) : Decidable (d.matches e) := by
  unfold Contract.matches
  infer_instance

def Entry.interval (e : Entry s root) (ty : Ty) : Option (Int × Int) :=
  (e.source.types.domain ty).map fun t => (t.lower,t.upper)

end ViveProofs.Libraries
