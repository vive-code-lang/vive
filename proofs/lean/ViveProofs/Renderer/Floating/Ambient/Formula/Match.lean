-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Ambient.Formula.Reader
import Vive.C.Floating.Ambient.Formula.Store
import ViveProofs.Renderer.Floating.Ambient.Guards
import ViveProofs.Arithmetic.Ambient.Formula.Correspondence

/-!
# Formula equivalence at a parsed C adapter

The required guard at each input is exact for its declared integer
kind. The checked cast therefore produces the same mathematical
integer as the source operand, or refuses before any numerical
query. After preflight the normalized C term has the same meaning
as its original source term. The resulting host-state relation
covers all permitted evaluation orders and fused choices.
-/

namespace ViveProofs.Renderer.Floating.Ambient.Formula

open Vive.IEEE Vive.IEEE.Ambient
open Vive.IEEE.Ambient.Formula
open Vive.C.Floating.Ambient (Test castInteger narrowRejects)
open Vive.C.Floating.Ambient.Formula (required argument? arguments)
open Vive.Core.Native.FloatingC.Ambient.Formula (Certificate)
open Arithmetic.Ambient.Formula (normalized_perform)

private theorem typed_integer (k : IntKind) (x : UInt64) :
    (if narrowRejects k x then none else some (Input.integer k (castInteger k x))) =
      (k.operand? x).map (Input.integer k) := by
  rw [← operand_eq]
  cases narrowRejects k x <;> rfl

theorem input_eq (k : InputKind) (x : UInt64) : argument? (required k) k x = read IntKind.operand? k x := by
  cases k with
  | fp => rfl
  | i32 => exact typed_integer .i32 x
  | i64 => exact typed_integer .i64 x
  | u32 => exact typed_integer .u32 x
  | u64 => exact typed_integer .u64 x

theorem arguments_eq (ks : List InputKind) (ws : List UInt64) :
    arguments (ks.map required) ks ws = extract IntKind.operand? ks ws := by
  induction ks generalizing ws with
  | nil => cases ws <;> rfl
  | cons k ks ih =>
    cases ws with
    | nil => rfl
    | cons => simp only [List.map_cons, arguments, extract, input_eq, ih]

variable (c : Certificate graph texts name symbol)

theorem prepare_eq (ws : List UInt64) : c.adapter.prepare ws = prepare c.program ws := by
  simp only [Vive.C.Floating.Ambient.Formula.Function.prepare, c.guards, c.body, Program.normal, arguments_eq]
  rfl

theorem execution_iff : c.adapter.Exec host xs start out stop ↔ c.program.Exec host xs start out stop := by
  simp only [Vive.C.Floating.Ambient.Formula.Function.Exec, prepare_eq, c.body, normalized_perform]
  rfl

end ViveProofs.Renderer.Floating.Ambient.Formula
