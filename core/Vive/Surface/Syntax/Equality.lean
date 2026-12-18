-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.DecideFields
import Vive.Surface.Syntax.Tree

/-! Compare located operands, including every token and argument. -/
namespace Vive.Surface.Expr

deriving instance DecidableEq for Token

mutual
  private def decideExpr (a b : Expr) : Decidable (a = b) :=
    withPtrEqDecEq a b fun _ => by decideFields a b decideExpr decideArgs

  private def decideArgs (a b : Array Expr) : Decidable (a = b) :=
    withPtrEqDecEq a b fun _ => by decideFields a b decideExpr decideList

  private def decideList (a b : List Expr) : Decidable (a = b) :=
    withPtrEqDecEq a b fun _ => by decideFields a b decideExpr decideList
end

instance : DecidableEq Expr := decideExpr

end Vive.Surface.Expr
