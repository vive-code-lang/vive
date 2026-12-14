-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Reader

/-! Branches in runtime helpers either return or continue in the
    remaining statements. A switch arm may also end at a break. -/
namespace Vive.C.Scalar.Header

structure Control (α : Type) where
  expr : Read Expr
  statement : Read (α → α)
  ret : Expr → α
  branch : Expr → α → α → α
  fallthrough : Option α

def Control.read (g : Control α) (ts : Tokens) := go ts.length ts
where
  go : Nat → Read α
    | _,ts@(.name "break" :: _) | _,ts@(.symbol "}" :: _) => g.fallthrough.map (·,ts)
    | _,.name "return" :: ts => (g.ret <$> g.expr <* Read.skip ";") ts
    | k+1,.name "if" :: .symbol "(" :: ts => do
      let (test,.symbol ")" :: ts) ← g.expr ts | none
      let (yes,ts) ← match ts with
        | .symbol "{" :: ts => (go k <* Read.skip "}") ts
        | .name "return" :: _ => go k ts
        | _ => none
      let (no,ts) ← go k ts
      return (g.branch test yes no,ts)
    | k+1,ts => (g.statement <*> go k) ts
    | 0,_ => none

end Vive.C.Scalar.Header
