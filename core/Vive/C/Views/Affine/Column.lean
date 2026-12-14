-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Reader

/-! The scalar affine reader and the tiled reader see the same
    column induction, cursor publication and two exit labels. -/
namespace Vive.C.Views.Affine.Column
open Scalar (Place Expr)
open Read (arg skip)

def assignment : Read (Place × Expr) := do
  let p ← Read.object
  let e ← arg "="
  skip ";"
  return (p,e)

private def cursor (name : String) : Read Place := do
  let (p,e) ← assignment
  guard (e == .load (.outer (.name name)))
  return p

def start : Read (Expr × Expr × Place) := do
  let n ← arg "{ const uint64_t aff_rows = UINT64_C(1), aff_columns ="
  let test ← arg "; if ("
  skip ") { for (uint64_t aff_column = 0; aff_column < aff_columns; ++aff_column) {"
  return (n,test,← cursor "aff_column")

def finish (p : Place) : Read (String × String) := do
  guard ((← cursor "aff_columns") == p)
  let exit ← Scalar.Parser.jump
  skip "} }"
  return (exit,← Read.label)

end Vive.C.Views.Affine.Column
