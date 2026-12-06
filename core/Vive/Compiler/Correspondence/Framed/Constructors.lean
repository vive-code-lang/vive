-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallInputs

/-! Constructor payloads follow declared field order. A moved place
    supplies its original slot until packing transfers custody. Other
    fields obtain their own typed slots before the next expression. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)

def zero (s : Site) (layout : Surface.Frame.ZeroShape) (dst : Option String := none) : Read String := do
  let out ← if let some name := dst then pure name else temporary layout.ty
  match layout with
  | .scalar _ .boolean => effect s "bool-set" [out,"false"]
  | .scalar _ (.fp _) => effect s "fp.from_bits" [out,"0"]
  | .scalar _ .word => effect s "set" [out,"0"]
  | .scalar .. => effect s "int.set" [out,"0"]
  | .store _ kind => effect s (kind ++ ".init") [out,"0"] .propagate
  | .array _ elem => effect s "array.fill" [out,← zero s elem]
  | .record _ members => effect s "pack" (out :: (← members.mapM fun child => zero s child))
  return out
termination_by sizeOf layout

private def payload (arg : Input) (ty : String) (later checked : Bool) : Read String := do
  if let some src := Surface.Frame.movedField? arg.term then return ← name src.text
  let out ← temporary ty
  discard <| arg.payload out checked
  let ctx ← read
  if later && !(ctx.calls.storageType? ty).any ctx.source.environment.shapes.forgettable then
    register arg.term.site ["drop",out] false
  return out

def construct (site : Site) (key : String) (args : List Input)
    (expected dst : Option String) (checked := false) : Read String := do
  let expected := (← dst.mapM typeOf).join <|> expected
  let some (ty, tag) ← constructorType? key expected | throw s!"unknown value constructor '{key}'"
  let fields ← liftM ((← read).source.environment.shapes.fields ty tag)
  let args ← if let some gap := args.find? (fun x => x.spelling == "..") then do
    let field ← liftM <| Input.inferred (← get).scope.fieldNames (sourceFields (← read) (← get)) args gap.term.site
    liftM (forwarded (Input.positional args) (fields.map fun f => field f.1 (fun _ => "")) Input.spelling)
    else pure args
  unless fields.length = args.length do throw "wrong number of constructor fields"
  let enclosing := (← get).scope
  let count := args.length
  let places ← (args.zip fields).zipIdx.mapM fun ((arg, f), i) =>
    payload arg f.2 (i+1 < count) (checked && tag.isNone)
  -- Packing ends the temporary obligations. Later refusals see the enclosing owners.
  modify fun s => {s with scope.closing := enclosing.closing, scope.rescue := enclosing.rescue,
                          scope.retry := enclosing.retry}
  let moves := args.any fun arg => (Surface.Frame.movedField? arg.term).isSome
  let target := Surface.Frame.constructorDestination? ty expected dst moves
  let x ← target.elim (temporary ty) pure
  match tag with
  | none => effect site "pack" (x :: places)
  | some label => effect site "inject" (x :: label :: places)
  let some out := dst | return x
  if x != out then effect site "move" [x, out]
  return out

end Vive.Compiler.Correspondence.Framed
