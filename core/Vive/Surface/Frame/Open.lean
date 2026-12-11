-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Frame.Parser

/-! Open a path through owned products. Each scope restores its fields
    in reverse order, including on an early return or propagated failure. -/
namespace Vive.Surface.Frame

private structure Pattern where
  tag : Option String := none
  labels : Option (List Token) := none

private def openingPattern : Compile Pattern := do
  unless ← accept "as" do return {}
  let arm := (← peekAt 1).text == "("
  let tag ← if arm then do
    let tag ← name
    expect "("
    pure (some tag.text)
  else pure none
  let mut labels := #[]
  while (← peek).text != (if arm then ")" else "{") do
    if arm && !labels.isEmpty then expect ","
    labels := labels.push (← if (← peek).text == ".." then take else name)
  if arm then
    expect ")"
    expect "?"
  return ⟨tag, some labels.toList⟩

private def openFields (site : Token) (root : String) (p : Pattern) (consume : Bool) : Compile Unit := do
  let some ty ← placeType root | problem site "expected a typed place"
  if ty.startsWith "ref<" then problem site "a shared reference cannot be opened for edit or move"
  let shapes := (← get).shapes
  let fields ← liftM <| shapes.fields ty p.tag
  let bindings ← match p.labels with
    | none => pure (fields.map fun _ => none)
    | some pattern => do
      let labels ← forwardPlaces site pattern (fields.map fun f => site.toSite.token f.1) Token.text
      unless labels.length == fields.length do problem site "expected a binding for each field"
      pure (labels.map some)
  let mut parts := #[]
  for ((field,fieldTy),binding) in fields.zip bindings do
    let t := if p.tag.isSome then shapes.caseType ty false fieldTy else fieldTy
    let n ← match binding with
      | some label => do
        let some dst ← visiblePlace? label.text | declare label t
        if (← get).types.contains dst then pure dst else declare label t
      | none => freshSlot t
    parts := parts.push n
    modify fun s => {s with projections := s.projections.insert (root ++ "." ++ field) n}
  let args := root :: p.tag.toList ++ parts.toList
  -- Register the inverse only on a hit. A miss still owns the original variant.
  match p.tag with
  | none =>
    emit site.toSite ("unpack" :: args)
    closeOnExit site.toSite ("pack" :: args) (!consume)
  | some _ =>
    emit site.toSite ("case" :: args ++ ["?"])
    closeOnExit site.toSite ("inject" :: args) (!consume)

def openPlace (body : Compile Unit) : Compile Unit := do
  let consume ← accept "move"
  unless consume do expect "edit"
  let site ← name
  let mut path := #[site.text]
  while ← accept "." do path := path.push (← name).text
  let next ← peek
  if next.text == "[" then
    problem next "pass the indexed place to a helper with 'edit' and open the record or variant inside that helper"
  let full ← resolve (selectedPath (← get).cursor.values? (String.intercalate "." path.toList))
  let root :: rest := full.splitOn "." | problem site "expected a typed place"
  captureUse root (if consume && rest.isEmpty then .take else .edit)
  let pattern ← openingPattern
  scopedBody do
    let projections := (← get).projections
    let mut slot := root
    for field in rest do
      openFields site slot {} false
      let some child := (← get).projections[slot ++ "." ++ field]? |
        problem site s!"unknown field '{field}'"
      slot := child
    openFields site slot pattern consume
    body
    modify fun s => {s with projections}

end Vive.Surface.Frame
