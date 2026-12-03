-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Exact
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

abbrev canonical {method : Type} := @Vive.C.Floating.ExactPlatform.canonical method

theorem reference_implements (p : Precision) (call : Invocation p method) :
    (meaning p call).bits p (canonical p call) := by
  cases call with
  | ofInt => exact pack_spec _ _ _ _ _ Nat.zero_lt_one
  | convert => exact convert_spec ..
  | sqrt => exact sqrt_spec ..
  | binary => exact binary_spec ..
  | fma => exact fma_spec ..

private theorem validity (p : Precision) (call : Invocation p method) : (meaning p call).valid p := by
  cases call with
  | ofInt => exact Nat.zero_lt_one
  | convert => exact operand_valid ..
  | sqrt => exact root_valid ..
  | binary => exact Exact.binary_valid (operand_valid ..) (operand_valid ..)
  | fma => exact Exact.add_valid (Exact.mul_valid (operand_valid ..) (operand_valid ..)) (operand_valid ..)

open Vive.C.Floating (Formula Fragment)
open Vive.C.Floating.ExactPlatform (determined)

theorem IEEEPlatform.exact (platform : IEEEPlatform host) (h : determined p op) :
    host p op = canonical p op := by
  have agree := (Root.agreement (reference_implements p op) (validity p op)).mpr (platform p op)
  change (! (decode p (canonical p op)).isNaN) = true at h
  cases e : decode p (canonical p op) <;> simp [e, Number.isNaN] at h
  all_goals simp [agrees,e] at agree; exact agree.symm

theorem IEEEPlatform.formula {get : Vive.C.Scalar.Lookup} (platform : IEEEPlatform host) (expr : Formula) (h : expr.determined get) :
    expr.eval host get = expr.eval canonical get := by
  cases expr with
  | integer => rfl
  | bits p c =>
    cases req : c.request get p with
    | none => simp [Formula.determined,req] at h
    | some op =>
      simp only [Formula.determined,req,Option.any_some] at h
      simp [Formula.eval,req,platform.exact h]

theorem IEEEPlatform.fragment (platform : IEEEPlatform host) (f : Fragment)
    (exact_ : f.exact addr store = some out) : f.exec host addr store = some out := by
  let read := (Vive.C.Scalar.State.enter [] store).lookup addr
  unfold Fragment.exact at exact_
  cases red : Vive.C.Floating.redirect read f.branch with
  | none => simp [read] at red; simp [red] at exact_
  | some label =>
    simp only [read] at red
    cases label with
    | some label => simpa [Fragment.exec,red] using exact_
    | none =>
      cases determined : f.rhs.determined read
      · simp only [read] at determined
        simp [red,determined,guard] at exact_
        contradiction
      · have calc_ := platform.formula f.rhs determined
        simp only [read] at determined calc_
        simpa [Fragment.exec,red,determined,calc_,guard] using exact_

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
