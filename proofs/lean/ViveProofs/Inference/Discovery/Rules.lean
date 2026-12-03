-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Domains
import ViveProofs.Inference.Discovery.Operators
import ViveProofs.Inference.Discovery.Schemes

/-! Each expression in the static discovery profile contributes its
    lexical equations on a compatible assignment. An expected type
    is one additional equation on the expression result. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

theorem generates (e : Static lang keys expr) : Generates lang keys expr := by
  induction e with
  | name key => exact generates_name key
  | number => exact generates_number
  | boolean => exact generates_boolean
  | procedure single head arity _ ih => exact generates_procedure single head arity ih
  | unary _ ih => exact generates_unary ih
  | binary _ _ left right => exact generates_binary left right
  | template single head arity _ ih => exact Handles.generates (handles_template head arity ih) single head
  | record single head arity _ ih => exact Handles.generates (handles_record head arity ih) single head
  | conversion single head _ ih => exact Handles.generates (handles_conversion head ih) single head

end ViveProofs.Inference.Discovery
