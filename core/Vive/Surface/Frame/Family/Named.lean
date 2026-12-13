-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Surface.Frame.Family.Arguments
import Vive.Surface.Frame.Family.Block

/-! Resolve a named invocation and give each capture and private local
    its own name before filling defaults that refer to earlier inputs. -/
namespace Vive.Surface.Frame.DeclarationFamily

def forwarded (origin : Option RowOrigin) (values : List Operand) : LocalKeys :=
  if let some row := origin then
    values.foldl (fun (keys : LocalKeys) x =>
      if x.input.captured then keys else
      let roles := x.supplied?.getD (marks row x.begin_ x.last x.text)
      if roles.marks.isEmpty && roles.modules.isEmpty then keys else keys.insert x.key {roles with declared:=false}) {}
  else {}

def bound (name : String) (family : DeclarationFamily) (args : List Operand) (origin : Option RowOrigin) : Use :=
  let keys := forwarded origin args
  let values := (args.filterMap Operand.capture?).toArray
  -- A capture gets its name when this invocation enters the caller's scope.
  let omitted := if keys.isEmpty && values.isEmpty then [] else args.filterMap fun x =>
    if let some src := x.default? then
      if !x.input.captured && x.begin_.pos == x.last.pos then some (x.key,src) else none
    else none
  let bindings := Std.HashMap.ofList (family.names.toList.zip (args.map (·.text)))
  {name,family,bindings,keys,values,omitted}

def applyTemplate (families : TemplateScope) (statements : Bool) (origin : Option RowOrigin)
    (name : Token) : Parse Use := do
  let some family := families.lookup? name.text | syntaxError name s!"unknown declaration family '{name.text}'"
  if family.statements != statements then syntaxError name "template used in the wrong context"
  let args ← operands family.parameters origin
  return bound name.text family args origin

def call (families : TemplateScope) (statements : Bool) (origin : Option RowOrigin := none) : Parse Use := do
  expect (if statements then "expand" else "instantiate")
  applyTemplate families statements origin (← reference)

def application (path line : String) (number : Nat) (families : TemplateScope) (statements := false) :=
  readLine (call families statements) path line number

def invoke (path : String) (r : ExpandedRow) (fs : TemplateScope) (statements := true) :=
  let origin := if r.origin.file.isSome || r.origin.fragment.isSome || !r.origin.caller.isEmpty then some r.origin else none
  readLine (call fs statements origin) path r.text r.origin.number

/-- Root positions are physical ordinals after declarations expand.
    Nested positions belong to their provider's ordered body. -/
structure Active where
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
def markedDefault (src : String) (env : Substitution.Bindings) (keys : LocalKeys) (file : String) :=
  let row := Substitution.scan src env 0 0 ⟨"",{number := 0, file := some file, fragment := some {source:=src,keys}}⟩
  let ts := (lexFrame "" row.text 0).toOption.getD #[]
  let roles := ts.foldl (fun k t => tokenOrigin k row.origin t (t.column-1)) {}
  (row.text,roles)

def scopedArguments (u : Use) : Substitution.Bindings × LocalKeys := Id.run do
  if u.omitted.isEmpty then return (u.bindings,u.keys)
  let mut env := u.bindings
  for name in u.family.locals?.getD #[] do env := env.erase name
  for (name,_) in u.omitted do env := env.erase name
  let mut bindings := u.bindings
  let mut keys := u.keys
  for (name,src) in u.omitted do
    let (value,roles) := markedDefault src env keys u.family.file
    env := env.insert name value
    bindings := bindings.insert name value
    if !roles.marks.isEmpty || !roles.modules.isEmpty then keys := keys.insert name roles
  return (bindings,keys)

def Use.completed (u : Use) : Use :=
  let args := scopedArguments u
  {u with bindings := args.1, keys := args.2}

end Vive.Surface.Frame.DeclarationFamily
