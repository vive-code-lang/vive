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

private def marker (arg : Input) : String :=
  match arg.term with
  | .name t | .unary t _ => t.text
  | _ => ""

private def implicitField (gap : Input) (key : String) : Input :=
  if let .name t := gap.term then
    {term := .name {t with text := key}, eval := fun out => do put t.toSite out (← name key)}
  else gap

private def payload (arg : Input) (ty : String) (later : Bool) : Read String := do
  if let .unary marker (.name src) := arg.term then
    if marker.text == "move" then return ← name src.text
  let out ← temporary ty
  discard <| arg.readAs (some out)
  let ctx ← read
  if later && !(ctx.calls.storageType? ty).any ctx.source.environment.shapes.forgettable then
    register arg.term.site ["drop",out] false
  return out

def construct (site : Site) (key : String) (args : List Input)
    (expected dst : Option String) : Read String := do
  let expected := (← dst.mapM typeOf).join <|> expected
  let some (ty, tag) ← constructorType? key expected | throw s!"unknown value constructor '{key}'"
  let fields ← liftM ((← read).source.environment.shapes.fields ty tag)
  let args ← match args.find? (fun x => marker x == "..") with
    | none => pure args
    | some gap => liftM <| forwarded args (fields.map fun f => implicitField gap f.1) marker
  unless fields.length = args.length do throw "wrong number of constructor fields"
  let enclosing := (← get).scope
  let count := args.length
  let places ← (args.zip fields).zipIdx.mapM fun ((arg, f), i) => payload arg f.2 (i+1 < count)
  -- Packing ends the temporary obligations. Later refusals see the enclosing owners.
  modify fun s => {s with scope.closing := enclosing.closing, scope.rescue := enclosing.rescue,
                          scope.retry := enclosing.retry}
  let x ← temporary ty
  match tag with
  | none => effect site "pack" (x :: places)
  | some label => effect site "inject" (x :: label :: places)
  let some out := dst | return x
  effect site "move" [x, out]
  return out

end Vive.Compiler.Correspondence.Framed
