-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Frame.Parser

/-! Open a path through owned products. Each scope restores its fields
    in reverse order, including on an early return or propagated failure. -/
namespace Vive.Surface.Frame

private structure Pattern where
  tag : Option String := none
  labels : Option (List Token) := none

private def patternLabel : Parse Token := do
  if (← Surface.peek).text == ".." then Surface.take else parseName

private def caseLabels : Compile (List Token) := do
  return (← syntaxP (Surface.Parser.parens patternLabel)).toList

private def fieldLabels (site : Token) (labels : List Token)
    (fields : List (String × String)) : Compile (List Token) := do
  let s ← get
  let labels ← expandRangeM site labels fields (·.text == "..") fun gap omitted =>
    omitted.mapM fun (field,_) => do
      if let some label := s.role? {gap with text := field} then return label
      if field == anonymousResult then return gap.toSite.token field
      -- The field still needs a slot, even when the fragment has no name for it.
      return gap.toSite.token (Identifier.privatePrefix ++ (← freshLabel))
  unless labels.length == fields.length do problem site "expected a binding for each field"
  return labels

/-- A match binds fresh places with the same field names as an opening. -/
def matchLabels (tag : Token) (fields : List (String × String)) : Compile (List Token) := do
  if fields.isEmpty then return []
  fieldLabels tag (← caseLabels) fields

private def openingPattern : Compile Pattern := do
  unless ← accept "as" do return {}
  if (← peekAt 1).text == "(" then
    let tag ← name
    let labels ← caseLabels
    expect "?"
    return ⟨some tag.text, some labels⟩
  let mut labels := #[]
  while (← peek).text != "<indent>" do labels := labels.push (← syntaxP patternLabel)
  return ⟨none, some labels.toList⟩

private def openFields (site : Token) (root : String) (p : Pattern) (consume : Bool) : Compile Unit := do
  let some ty ← placeType root | problem site "expected a typed place"
  if (← get).calls.reborrows ty then problem site "a shared reference cannot be opened for edit or move"
  let shapes := (← get).shapes
  let fields ← liftM <| shapes.fields ty p.tag
  let bindings ← match p.labels with
    | none => pure (fields.map fun _ => none)
    | some pattern => do pure ((← fieldLabels site pattern fields).map some)
  if !consume && (← get).calls.hasDisposer ty then
    for ((field,t),binding) in fields.zip bindings do
      let some label := binding | continue
      let path : Surface.NamedPlace := {root, fields := [site.toSite.token field], ty := t}
      (← get).checkLocal label (some path)
      if let some old ← visiblePlace? label.text then
        if let some prior := (← get).types[old]? then
          let calls := (← get).calls
          unless calls.storageType? prior == calls.storageType? t do
            problem label s!"expected {t} for '{label.text}', found {prior}"
          emit site.toSite ["clear",old]
          -- Earlier aliases and closures still name this destination.
          for (key,alias) in (← get).cursor.fieldNames do
            if alias.root == old then
              let target := {alias with root := path.root,fields := path.fields ++ alias.fields}
              modify (·.bindPlace key target)
          modify fun st => {st with localCalls := st.localCalls.map fun _ fn =>
            {fn with actuals := fn.actuals.map fun (n,mode) =>
              (if n == old then path.spelling else n,mode)}}
      modify fun st =>
        let st := st.bindPlace label.text path
        {st with scope := st.scope.insert label.text,scopeNames := st.scopedName label root (some t)}
    return
  let mut parts := #[]
  for ((field,t),binding) in fields.zip bindings do
    let n ← match binding with
      | some label => do
        let some dst ← visiblePlace? label.text | declare label t
        syntaxP ((← get).checkDestination label)
        if (← get).types.contains dst then pure dst else declare label t
      | none => freshSlot t
    parts := parts.push n
    modify fun s => {s with projections := s.projections.insert (root ++ "." ++ field) n}
  let args := root :: (p.tag.map SourceSlots.operandName).toList ++ parts.toList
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
  let full ← resolveOperand {site with text := selectedPath (← get).cursor.values? (String.intercalate "." path.toList)}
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
