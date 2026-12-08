-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.TypePolicy
import ViveProofs.Parser.Cursor

/-! The type-default and family-default declarations both end with
    one arithmetic mode and an optional ambient marker. -/
namespace ViveProofs.Parser.Headers
open Vive.Source (ArithmeticMode)
open Vive.Surface (Cursor)

def ArithmeticPolicy (s : Cursor) (mode : ArithmeticMode) (t : Cursor) :=
  let ambient := (token (advance s)).text == "ambient"
  ArithmeticMode.read? (token s).text ambient = some mode ∧ (if ambient then advance (advance s) else advance s) = t

theorem arithmetic_policy_iff {m : ArithmeticMode} : Reads Vive.Surface.Frame.Logical.arithmeticPolicy s m t ↔ ArithmeticPolicy s m t := by
  by_cases h : (token (advance s)).text = "ambient"
  · cases e : ArithmeticMode.read? (token s).text true <;>
      simp [Vive.Surface.Frame.Logical.arithmeticPolicy,ArithmeticPolicy,h,e,accept_bind,and_assoc,eq_comm,and_comm]
  · have no : ((token (advance s)).text == "ambient") = false := by simp [h]
    cases e : ArithmeticMode.read? (token s).text false <;>
      simp [Vive.Surface.Frame.Logical.arithmeticPolicy,ArithmeticPolicy,no,h,e,accept_bind,and_assoc]

end ViveProofs.Parser.Headers
