-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Types
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.Range

/-! Bind labels, literal defaults and input groups before evaluating operands. -/
namespace Vive.Surface.Frame

export Source (inputLabels)

def inputLabel (names : Std.HashMap String String) (slot : String) := names.getD slot slot

def inputDefaults (target : Option Source.LogicalCall) :=
  Std.HashMap.ofList ((target.bind (·.defaults?)).getD [])

/-- Select a signature group by its place path. A private place or a
    bound projection can have the same authored name as a group. -/
def operandPath? : Expr → Option Token
  | .name t => some t
  | .field base field => (operandPath? base).map fun t => {t with text := t.text ++ "." ++ field.text}
  | _ => none

/-- A range can lend a place or create a fresh value. Transferring an
    existing place requires an explicit move. -/
def operandMode (range : OperandRange) (marker : String) :=
  if marker == "move" || (range matches .fill _) then "" else marker

private def groupSource? (scope : Source.InputGroups) (range : Option OperandRange) : Option Token := do
  let some (.fields x) := range | none
  let root ← operandPath? x
  guard (scope.widths.contains root.text)
  return root

/-- Source qualifiers can differ at the two ends of a call. A relative
    field name denotes the same component inside the source group. -/
private def groupKey (scope : Source.InputGroups) (root : String) (path : List String) : String :=
  let key := ".".intercalate path
  if scope.members.contains (root ++ "." ++ key) then key
  else match path with
    | _ :: next :: tail => groupKey scope root (next :: tail)
    | _ => key

@[inline] def groupMembers (key : β → String) (supply : β → String → Except String α) :=
  selectOverrides key supply (fun label => .error s!"'{label.text}' is outside the forwarded range or out of order")

def constructorCall? (defaults : List (String × Int)) : Option Source.LogicalCall :=
  if defaults.isEmpty then none else some {defaults? := some defaults}

inductive ArgumentForm where
  | positional | named | forwarded

/-- An explicit range selects its source even when it has named overrides. -/
@[inline] def argumentForm [ForIn Id ρ α] (args : ρ) (term : α → Expr) : ArgumentForm := Id.run do
  let mut form := ArgumentForm.positional
  for arg in args do
    let e := term arg
    if (operandRange? e).isSome then return .forwarded
    if (namedArgument? e).isSome then form := .named
  return form

def labeledOperand? (expr : α → Expr) (unlabel : α → Expr → α) (a : α) :=
  (namedArgument? (expr a)).map fun (label,e) => (label, unlabel a e)

/-- Logical inputs, frame places and record fields use the same suffix.
    Only a declared literal can fill an omitted position. -/
def declaredOperands (kind : String) (site : Site) (defaults : Std.HashMap String Int)
    (fields : List β) (key : β → String) (args : List α) (named : α → Option (Token × α))
    (literal : Expr → α) (label : String → String := id) : Except String (List α) :=
  namedSuffix kind fields (label ∘ key) args named fun f =>
    defaults[key f]?.map (literal ∘ defaultLiteral site)

def constructorOperands (site : Site) (defaults : List (String × Int))
    (fields : List (String × String)) (args : List α)
    (expr : α → Expr) (unlabel : α → Expr → α) (literal : Expr → α) :
    Except String (List α) := do
  let form := argumentForm args expr
  if form matches .forwarded then return args
  if (form matches .positional) && (defaults.isEmpty || args.length ≥ fields.length) then return args
  declaredOperands "record field" site (.ofList defaults) fields Prod.fst args (labeledOperand? expr unlabel) literal

/-- A source group is a set of visible input places. Both call readers
    select those places by name before evaluating any explicit operands. -/
def groupArguments (scope : Source.InputGroups) (target : Option Source.LogicalCall) (args : List α) (fields : List β)
    (term : α → Expr) (setTerm : α → Expr → α) (place : Expr → String → α)
    (key : β → String) (mode : β → Expr → String)
    (completeFrame := false) (available : Token → Bool := fun _ => true) : Except String (List α) := do
  if scope.widths.isEmpty then return args
  let range := fun a => operandRange? (term a)
  let group := fun a => groupSource? scope (range a)
  unless args.any (fun a => (group a).isSome) do return args
  let paths := Std.HashMap.ofList ((target.bind (·.inputPaths?)).getD [])
  let defaults := inputDefaults target
  let named := fun a => namedArgument? (term a)
  let fixedGroups := completeFrame || (args.filter fun a => (range a).isSome).length > 1
  let width := fun a => if fixedGroups then (group a).bind (fun r => scope.widths[r.text]?) else none
  let mut fixed := 0
  let mut holes := 0
  for a in args do
    if (named a).isSome then continue
    if let some n := width a then fixed := fixed+n
    else if (range a).isSome then holes := holes+1
    else fixed := fixed+1
  if fixed > fields.length || holes > 1 then throw "input groups exceed the declared places"
  let gap := fields.length - fixed
  let mut pending := args
  let mut slots := fields
  let mut result := #[]
  for _ in args do
    let a::tail := pending | break
    if (named a).isSome then throw "a named operand must immediately follow an argument range"
    let (labels,rest) := if (range a).isSome then tail.span fun arg => (named arg).isSome else ([],tail)
    let n := if (range a).isSome then (width a).getD gap else 1
    if let some source := group a then
      let root := source.text
      unless available source do
        throw s!"pass the input group '{root.takeWhile (· != '.')}' to expand as a syntax argument"
      let overrides := labels.filterMap (labeledOperand? term setTerm)
      let qualified := Std.HashSet.ofList (overrides.filterMap fun (label,_) =>
        if label.text.contains '.' then some label.text else none)
      let memberKey := fun f => Id.run do
        let path := paths.getD (key f) [key f]
        if !qualified.isEmpty then
          let full := ".".intercalate path
          if qualified.contains full then return full
        return groupKey scope root path
      let supply := fun f k => do
        let path := root ++ "." ++ k
        if let some r := scope.members[path]? then
          let e := Expr.name {source with text := r, role := .groupInput path}
          return place e (operandMode .scope (mode f e))
        let some n := defaults[key f]? | throw s!"input group '{root}' has no member '{k}'"
        return place (defaultLiteral source.toSite n) ""
      let selected := slots.take n
      let finalGroup := holes == 0 && !(rest.any fun arg => (range arg).isSome)
      -- Immediately following labels first override this group. Once its
      -- width is fixed, later operands use ordinary named-suffix rules.
      let within := if finalGroup && gap != 0 && !labels.isEmpty then
        let keys := Std.HashSet.ofList (selected.map memberKey)
        overrides.takeWhile (fun (label,_) => keys.contains label.text)
      else overrides
      result ← groupMembers memberKey supply selected within result
      if finalGroup then
        let trailing := labels.drop within.length ++ rest
        if trailing.any (fun arg => (named arg).isSome) then
          let kind := if completeFrame then "frame place" else "input"
          let suffix ← declaredOperands kind (term a).site defaults (slots.drop n) key
            trailing (labeledOperand? term setTerm) (fun e => place e "") (inputLabel (inputLabels target))
          return result.toList ++ suffix
    else
      result := result.push a ++ labels.toArray
    pending := rest
    slots := slots.drop n
  return result.toList

end Vive.Surface.Frame
