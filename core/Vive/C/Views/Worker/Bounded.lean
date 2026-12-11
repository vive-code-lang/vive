-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser
import Vive.C.Views.Worker.Variables

/-! Read a conditional transfer into a bounded copy. The
    alternative is the actual label at the fallthrough. -/
namespace Vive.C.Views
open Scalar (Expr Tokens)

structure Edges where
  yes : String
  no : String
  deriving Repr, DecidableEq

structure Bounded where
  cond_ : Expr
  edges : Edges
  deriving Repr, DecidableEq

def Bounded.choose (b : Bounded) (get : Scalar.Lookup) :=
  (test get b.cond_).map fun flag => if flag then b.edges.yes else b.edges.no

def Bounded.parse (ts : Tokens) : Option (Bounded × Tokens) := do
  let .name "if" :: .symbol "(" :: ts := ts | none
  let (cond_,.symbol ")" :: ts) ← Scalar.Parser.expression {} ts | none
  let (yes,ts) ← Scalar.Parser.jump ts
  let .name no :: .symbol ":" :: _ := ts | none
  return (⟨cond_,⟨yes,no⟩⟩,ts)

end Vive.C.Views
