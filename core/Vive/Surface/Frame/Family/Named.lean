-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Surface.Frame.Family.Arguments
import Vive.Surface.Frame.Family.Block

/-! Resolve a named invocation and give each capture and private local
    its own name before filling defaults that refer to earlier inputs. -/
namespace Vive.Surface.Frame.DeclarationFamily

def forwarded (origin : Option RowOrigin) (values : List Operand) : LocalKeys :=
  if let some row := origin.filter (·.fragment.isSome) then
    values.foldl (fun (keys : LocalKeys) x =>
      if x.input.captured then keys else
      let roles := x.supplied?.getD (marks row x.begin_ x.last x.text)
      if roles.isEmpty then keys else keys.insert x.key {marks:=roles}) {}
  else {}

def bound (name : String) (family : DeclarationFamily) (args : List Operand) (origin : Option RowOrigin)
    (after? : Option Source.ArithmeticMode := none) (scope : TemplateScope := {}) : Use :=
  let keys := forwarded origin args
  let values := (args.filterMap Operand.capture?).toArray
  -- A capture gets its name when this invocation enters the caller's scope.
  let omitted := if keys.isEmpty && values.isEmpty then [] else args.filterMap fun x =>
    if let .fallback src := x.input then
      if x.begin_.pos == x.last.pos then some (x.key,src) else none
    else none
  ⟨name,family,Std.HashMap.ofList (family.names.toList.zip (args.map (·.text))),
    keys, values, Thunk.pure (.ok {}),after?,omitted,scope,.pure {}⟩

def callHead (statements : Bool) : Parse Bool := do
  if !statements && (← peek).text == "defaults" then
    expect "defaults"
    expect ".."
    return true
  if !statements || (← peek).text == "expand" then
    expect (if statements then "expand" else "instantiate")
  return false

/-- A declaration header can offer an arithmetic default on its first content row. -/
def declaredMode? (family : DeclarationFamily) (args : List Operand) : Option Source.ArithmeticMode := do
  let first ← family.body.find? FamilyBody.content
  let row := first.trim
  if !FamilyDirective.starts row.toSubstring "defaults" then none else
  let bindings := Substitution.environment family.names (args.map (·.text)).toArray
  (Logical.defaultsPolicy (Substitution.text row bindings)).toOption

def callMode (policy : Bool) (family : DeclarationFamily) (args : List Operand) :
    Parse (Option Source.ArithmeticMode) := do
  if !policy then return none
  let next ← peek
  if next.text == "<eof>" then
    let some mode := declaredMode? family args | syntaxError next "expected a mode or a family with leading defaults"
    return some mode
  return some (← Logical.arithmeticPolicy)

def call (families : TemplateScope) (statements : Bool) (origin : Option RowOrigin := none) : Parse Use := do
  let policy ← callHead statements
  let name ← identifier
  let some family := families.lookup? name.text | syntaxError name (families.unknown name.text)
  if family.statements != statements then syntaxError name "template used in the wrong context"
  let args ← operands family.parameters origin policy
  return bound name.text family args origin (← callMode policy family args) families

def application (path line : String) (number : Nat) (families : TemplateScope) (statements := false) :=
  readLine (call families statements) path line number

/-- Read the header in its definition's scope, after all family names are known. -/
def definitionMode? (family : DeclarationFamily) (scope : TemplateScope) : Option Source.ArithmeticMode := do
  let (number,row) ← family.modeUse?
  let use ← (application family.file row number scope).toOption
  use.after?

def initialMode (family : DeclarationFamily) (scope : TemplateScope) : Source.ArithmeticMode :=
  if family.modeUse?.isNone then family.arithmetic else
    (scope.published.definitionMode? family <|> family.definitionMode? scope).getD family.arithmetic

def Use.initialMode (u : Use) := u.family.initialMode u.scope

def invoke (path : String) (r : ExpandedRow) (fs : TemplateScope) (statements := true) :=
  let origin := if r.origin.fragment.isSome || !r.origin.caller.isEmpty then some r.origin else none
  readLine (call fs statements origin) path r.text r.origin.number

/-- Root positions are physical ordinals after declarations expand.
    Nested positions belong to their provider's ordered body. -/
structure Active where
  veto : Std.HashSet (List Nat) := {}
  site? : Option (ExpandedRow → Option (String → Bool)) := none
  root : Nat
  parents : List (String × Nat) := []
  privateRoots : PrivateRoots := .pure {}

def Active.address (a : Active) (line : Nat) := line :: a.root :: a.parents.map Prod.snd

def Use.scoped (u : Use) (first : Nat) (active : Active) : Use :=
  let names := u.privateKeys
  if names.isEmpty then {u with privateRoots := active.privateRoots} else
    let address := (active.address first).map toString
    let stem := privateStem ++ String.intercalate "_" address ++ "_"
    let locals := (u.family.locals?.getD #[]).size
    let (bindings,keys) := Analysis.Indexed.foldlArray names (u.bindings,u.keys) fun (bindings,keys) i key =>
      let value := stem ++ toString i
      let entry := { marks := [(0,{width:=value.length})], declared := i < locals : LocalKey }
      (bindings.insert key value, keys.insert key entry)
    let parent := active.privateRoots
    let privateRoots := Thunk.mk fun _ =>
      names.foldl (fun roots key => roots.insert (privateSymbol bindings[key]!)) parent.get
    {u with bindings,keys,privateRoots}

/-- Expand a default under the preceding parameters' final bindings, retaining
    the same private-name marks as an explicitly forwarded operand. -/
def markedDefault (src : String) (env : Substitution.Bindings) (keys : LocalKeys) :=
  let row := Substitution.scan src env 0 0 ⟨"",{number := 0, fragment := some {source:=src,keys}}⟩
  let ts := (lexFrame "" row.text 0).toOption.getD #[]
  let roles := ts.toList.filterMap fun t =>
    (row.origin.privateMark? t.column t.text).map fun mark => (t.column-1,mark)
  (row.text,roles)

def scopedArguments (u : Use) : Substitution.Bindings × LocalKeys := Id.run do
  if u.omitted.isEmpty then return (u.bindings,u.keys)
  let mut env := u.bindings
  for name in u.family.locals?.getD #[] do env := env.erase name
  for (name,_) in u.omitted do env := env.erase name
  let mut bindings := u.bindings
  let mut keys := u.keys
  for (name,src) in u.omitted do
    let (value,roles) := markedDefault src env keys
    env := env.insert name value
    bindings := bindings.insert name value
    if !roles.isEmpty then keys := keys.insert name {marks:=roles}
  return (bindings,keys)

def Use.completed (u : Use) : Use :=
  let args := scopedArguments u
  {u with bindings := args.1, keys := args.2}

end Vive.Surface.Frame.DeclarationFamily
