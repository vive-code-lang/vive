-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Formula.Check
import Vive.IEEE.Ambient.Formula.Program
import Vive.Core.Reference.Ambient.Oracle

/-!
# Formula declarations at a scalar provider boundary

The source expression’s positional kind analysis supplies its
incoming frame. The result analysis supplies each outgoing carrier.
A region declaration uses driver evaluation at a standalone leaf
call. Its separate loop policy is carried by the original declaration.
-/

namespace Vive.Core.Reference.Ambient.Formula

open IEEE IEEE.Ambient.Formula

def style : ExpressionPolicy → Style
  | .strictCall => .strictCall
  | .nativeCall | .region | .orderedRegion => .driver

private def build (s : Style) (p : Precision) (first : Expression) (rest : List Expression) : Option IEEE.Ambient.Formula.Program := do
  let inputs ← (first.argumentKinds p rest).toOption
  let terms := first::rest
  let results ← (terms.mapM Expression.resultType).toOption
  return ⟨s,p,inputs.toList,terms,results⟩

def program? : AmbientOp → Option IEEE.Ambient.Formula.Program
  | .expression p e => build .expression p e []
  | .expressionCall p e policy => build (style policy) p e []
  | .expressionGroup p a b rest => build .driver p a (b::rest)
  | _ => none

end Vive.Core.Reference.Ambient.Formula
