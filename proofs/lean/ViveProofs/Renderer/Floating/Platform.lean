-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Model
import ViveProofs.Arithmetic.Floating.Policy

/-!
# IEEE result contract of the C target

`meaning` gives the exact input to the rounding stage of each
floating C primitive. `IEEEPlatform` is the target assumption on
integer and precision casts, ordinary and domain square roots,
binary operations and the fused multiply-add. Each primitive must
return a permitted encoding under nearest-even rounding with gradual
underflow. Invalid results allow any quiet NaN.

`reference_implements` supplies a concrete implementation from the
integer reference functions. The renderer proofs are parametric in
the implementation, including its choice of quiet NaN payloads.
-/

namespace ViveProofs.Renderer.Floating

open Vive.IEEE
open Vive.C.Floating (Invocation Platform)
open Arithmetic.Floating

/-- The mathematical result of the typed C primitive. -/
def meaning (p : Precision) {method : Type} : Invocation p method → Root
  | .ofInt n => .known (.rational (decide (n < 0)) n.natAbs 1 0)
  | .convert src x => .known (operand src x)
  | .sqrt _ x => root p x
  | .binary op x y => .known (Exact.binary op (operand p x) (operand p y))
  | .fma x y z => .known (((operand p x).mul (operand p y)).add (operand p z))

def IEEEPlatform (host : Platform) := ∀ p call, (meaning p call).permitted p (host p call)

def canonical {method : Type} : (p : Precision) → Invocation p method → Raw p
  | p, .ofInt n => pack p (decide (n < 0)) n.natAbs 1 0
  | p, .convert src x => convert src p x
  | p, .sqrt _ x => sqrt p x
  | p, .binary op x y => op.apply p x y
  | p, .fma x y z => fma p x y z

theorem reference_implements (p : Precision) (call : Invocation p method) :
    (meaning p call).bits p (canonical p call) := by
  cases call with
  | ofInt => exact pack_spec _ _ _ _ _ Nat.zero_lt_one
  | convert => exact convert_spec ..
  | sqrt => exact sqrt_spec ..
  | binary => exact binary_spec ..
  | fma => exact fma_spec ..

theorem reference_platform : IEEEPlatform canonical := fun p call => Root.allows (reference_implements p call)

/-- Parametrize the simulation by the reference or permitted result
    relation. Fixed results include integer branches and raw transport. -/
structure Contract (host : Platform) (choose : Prediction → Option Vive.Core.Reference.Value → Prop) : Prop where
  allows : ∀ {pred v}, choose pred v → pred.permitted v
  fixed : ∀ v, choose (.fixed v) v
  rounded : ∀ p call, choose (.rounded p (meaning p call)) (some (.fp p (host p call)))

theorem IEEEPlatform.contract (ok : IEEEPlatform host) : Contract host Prediction.permitted :=
  ⟨fun h => h, fun _ => rfl, fun p call => ⟨_, rfl, ok p call⟩⟩

theorem reference_contract : Contract canonical Prediction.reference :=
  ⟨Prediction.allows, fun _ => rfl, fun p call => ⟨_, rfl, reference_implements p call⟩⟩

end ViveProofs.Renderer.Floating
