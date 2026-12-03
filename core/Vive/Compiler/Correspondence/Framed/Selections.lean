-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs

/-! Resolve each indexed selector against its declared shape. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Site)

structure Subscript where
  kind : String
  element : String
  fields : List String

structure Selected where
  root : String
  steps : Array Subscript
  ty : String

private def PlacePath.resolve : PlacePath → Read (Option Selected)
  | .root key fields => do
    let place := ".".intercalate (key.text :: fields.reverse.map Token.text)
    let some ty ← typeOf place | return none
    return some ⟨← name place,#[],ty⟩
  | .index p _ _ fields => do
    let some base ← p.resolve | return none
    let shapes := (← read).source.environment.shapes
    let some (kind, elem) := shapes.indexed? base.ty | return none
    let fields := fields.reverse.map Token.text
    let ty ← liftM (shapes.project elem fields)
    return some {base with steps := base.steps.push ⟨kind,elem,fields⟩,ty}

def selected? (e : Expr) : Read (Option Selected) := do
  let some path@(.index ..) := PlacePath.parse e | return none
  path.resolve

end Vive.Compiler.Correspondence.Framed
