-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Cells
import Vive.Surface.Frame.Family.Range
import Vive.Surface.Frame.Substitution

/-! A static loop binds names or tuples from literals and visible declarations. -/
namespace Vive.Surface.Frame
open scoped Pass.Recursion

structure Family where
  names : Array String
  rows : Array (Array String)

namespace Family

/-- Declaration templates can see codes. A procedure can also enumerate
    fields once its record declarations have been resolved. -/
structure Scope where
  codes : Codes := {}
  fields? : String → Option (List (String × String)) := fun _ => none
  collection : String → String := id
  sites : Array RowOrigin := #[]
  rowBindings : Thunk Substitution.Bindings := .pure {}

def Scope.privateRoots (s : Scope) (line : Nat) :=
  s.sites[line-1]?.map RowOrigin.privateRoots |>.getD (.pure {})

def fieldRows (fields : List (String × String)) (indexed : Bool) : Array (Array String) :=
  fields.toArray.mapIdx fun i (field, _) => if indexed then #[field, toString i] else #[field]

def Scope.memberRows (s : Scope) (name : String) (tuple : Bool) (arity : Nat) :
    Except String (Array (Array String)) :=
  match s.codes.group? name with
  | some group =>
    if tuple then CodeColumns.bindings s.codes group arity
    else .ok (group.members.map fun (member, _) => #[member])
  | none =>
    if let some reason := s.codes.ambiguity? name then .error reason else
    match s.fields? name with
    | none => .error s!"unknown code family or record '{name}'"
    | some fields =>
      if tuple && arity != 2 then .error "expected a field name or (field, index)"
      else .ok (fieldRows fields tuple)

def Scope.rows (s : Scope) (name : String) (tuple : Bool) (arity : Nat) :
    Except String (Array (Array String)) :=
  match s.codes.namedRows? name with
  | none => s.memberRows name tuple arity
  | some (.invalid error) => .error error
  | some (.table t) =>
    if (s.codes.group? name).isSome || (s.fields? name).isSome then .error s!"ambiguous collection '{name}'"
    else if t.width != arity then .error s!"static table '{name}' has {t.width} columns, found {arity} binders"
    else .ok t.rows

/-- Only a comma immediately after the first binder introduces a position.
    Parenthesized tuples bind the fields of the row itself. -/
def index? (tuple joined : Bool) : Parse (Option String) := do
  let width := if (← peek).text == "{" then 3 else 1
  let next ← peekAt width
  if tuple || next.text != "," then return none
  let name ← parameter joined
  expect ","
  return some name

structure Binders where
  tuple : Bool
  index? : Option String
  fields : Array String

def Binders.names (b : Binders) := b.index?.elim b.fields fun i => #[i] ++ b.fields

def Binders.fresh (b : Binders) :=
  b.index?.isNone || Vive.allDistinct ((boundNames true b.names.toList).map unbraced)

def Binders.family (b : Binders) (rows : Array (Array String)) : Family :=
  ⟨b.names, if b.index?.isSome then rows.mapIdx (fun i fields => #[toString i] ++ fields) else rows⟩

def binders (joined : Bool) : Parse Binders := do
  let tuple ← accept "("
  let index ← index? tuple joined
  let fields ← parameters tuple joined true
  let b := Binders.mk tuple index fields
  unless b.fresh do syntaxError (← peek) "duplicate family parameter"
  return b

/-- A declaration parameter may supply a literal list in place of a name.
    Its items use the ordinary row reader, including tuple arity checks. -/
def Scope.boundRows (s : Scope) (name : String) (tuple : Bool) (arity : Nat) :
    Except String (Array (Array String)) := do
  let source := s.collection name
  if source.front != '[' then return ← s.rows source tuple arity
  let path := name
  let tokens ← lexFrame path source 1
  return (← Pass.finish (literal arity <* expect "<eof>") {path,tokens}).1

/-- A table cell can refer to a captured input or a forwarded place.
    Substitute marked spans from right to left so offsets remain valid. -/
private def argumentCell (site : RowOrigin) (key value : String) : String :=
  match site.fragment.bind (fun f => f.keys.find? key) with
  | none => value
  | some local_ =>
    let marks := local_.marks.mergeSort fun a b => a.1 >= b.1
    marks.foldl (fun s (offset,mark) =>
      let name := match mark.use with
        | .member key => key
        | _ => privateSymbol ((s.drop offset).take mark.width)
      s.take offset ++ name ++ s.drop (offset + mark.width)) value

/-- Resolve the caller's private places once per selection. An argument
    naming a local static binding carries the value of that binding. -/
def Scope.bindings (s : Scope) (selector : Token) : Substitution.Bindings :=
  let env := s.rowBindings.get
  match s.sites[selector.line-1]? with
  | none => env
  | some site =>
    site.caller.fold (init := env) fun out key value =>
      let name := argumentCell site key value
      out.insert key (env.getD name name)

def contextualCell (env : Substitution.Bindings) (cell : String) :=
  if pathCell cell || cell.contains ':' then Substitution.text cell env
  else env.getD cell cell

/-- Symbolic table cells see the arguments of this source row followed
    by its static bindings. Code members and record fields keep their names. -/
def Scope.contextualRows (s : Scope) (selector : Token) (rows : Array (Array String)) :=
  let key := s.collection selector.text
  if key.front == '[' || (s.codes.namedRows? key).isSome then
    let env := s.bindings selector
    if env.isEmpty then rows else rows.map fun row => row.map (contextualCell env)
  else rows

def table (scope : Option Scope) (tuple : Bool) (arity : Nat) : Parse (Array (Array String)) := do
  if let some s := scope then
    unless (← peek).text == "[" do
      let group ← identifier
      match s.boundRows group.text (tuple || arity > 1) arity with
      | .ok rows => return s.contextualRows group rows
      | .error msg => syntaxError group msg
  literal arity

def rangeRows (lo hi : Nat) :=
  Array.ofFn fun (i : Fin (hi-lo)) => #[toString (lo+i.val)]

def numericBound (scope : Option Scope) (part : String) : Parse Nat := do
  let value ← take
  let text := (scope.map fun s => if Identifier.valid value.text then s.collection value.text else value.text).getD value.text
  let bound := {value with text}
  unless text.front.isDigit do syntaxError bound s!"expected a literal static range {part}"
  number bound

def rangeWidth (scope : Option Scope) (s : Cursor) :=
  if scope.isSome then (Range.extra? s.tokens s.pos).getD 0 + 1 else 1

def rangeBound (scope : Option Scope) (part : String) : Parse Nat := do
  if let some env := scope then
    let s ← get
    if let some extra := Range.extra? s.tokens s.pos then
      let n ← liftM (Range.value env.codes s (extra+1))
      set {s with pos := s.pos + (extra+1)}
      return n
  numericBound scope part

def selection (scope : Option Scope) (tuple : Bool) (arity : Nat) : Parse (Array (Array String)) := do
  let first ← peek
  let width := rangeWidth scope (← get)
  unless rangeMark first || explicitRange first (← peekAt width) do return ← table scope tuple arity
  let lo ← if rangeMark first then pure 0 else rangeBound scope "start"
  let dots ← take
  unless arity == 1 do syntaxError dots "a static range binds one name"
  let hi ← rangeBound scope "limit"
  return rangeRows lo (hi + (dots.text == "..=").toNat)

/-- Stop at the selector so outer bindings cannot replace a new binder. -/
def loopHead (joined splice : Bool) : Parse Binders := do
  expect "static"
  expect (if splice then "expand" else "for")
  let b ← binders joined
  expect "in"
  return b

end Family

def familyHeader (scope : Option Family.Scope) (splice := false) : Parse Family := do
  let b ← Family.loopHead scope.isSome splice
  let rows ← Family.selection scope b.tuple b.fields.size
  return b.family rows

end Vive.Surface.Frame
