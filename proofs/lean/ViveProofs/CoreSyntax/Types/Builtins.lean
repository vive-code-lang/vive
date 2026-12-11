-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeConstructors

/-! The names that distinguish Core fields and exclude nominal declarations. -/
namespace ViveProofs.CoreSyntax.Types
open Vive.Core

def compoundNames := ["view","mutview","array","range","destinations","destination","cell","buffer","slots","compact","ref","slice","mutslice"]

theorem reserved_eq (name : String) :
    reservedTypeName name = ((TypeExpr.builtinAtom name).isSome || compoundNames.contains name) := by
  apply Bool.eq_iff_iff.mpr
  unfold reservedTypeName TypeExpr.builtinUnary
  split <;> simp_all [compoundNames,or_assoc]

end ViveProofs.CoreSyntax.Types
