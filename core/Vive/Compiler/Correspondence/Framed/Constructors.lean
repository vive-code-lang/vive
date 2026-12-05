-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallInputs

/-! Constructor payloads follow declared field order. A moved place
    supplies its original slot until packing transfers custody. Other
    fields obtain their own typed slots before the next expression. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)

private def payload (arg : Input) (ty : String) : Read String := do
  if let .unary marker (.name src) := arg.term then
    if marker.text == "move" then return ← name src.text
  let out ← temporary ty
  discard <| arg.readAs (some out)
  return out

def construct (site : Site) (key : String) (args : List Input)
    (expected dst : Option String) : Read String := do
  let expected := (← dst.mapM typeOf).join <|> expected
  let some (ty, tag) ← constructorType? key expected | throw s!"unknown value constructor '{key}'"
  let fields ← liftM ((← read).source.environment.shapes.fields ty tag)
  unless fields.length = args.length do throw "wrong number of constructor fields"
  let places ← (args.zip fields).mapM fun (arg, f) => payload arg f.2
  let x ← temporary ty
  match tag with
  | none => effect site "pack" (x :: places)
  | some label => effect site "inject" (x :: label :: places)
  let some out := dst | return x
  effect site "move" [x, out]
  return out

end Vive.Compiler.Correspondence.Framed
