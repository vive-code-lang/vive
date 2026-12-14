-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Surface.Frame.Family.Arguments
import Vive.Surface.Frame.Family.Block

/-! Resolve a named invocation and give each capture and private local
    its own name before filling defaults that refer to earlier inputs. -/
namespace Vive.Surface.Frame.DeclarationFamily

def forwarded (origin : Option RowOrigin) (values : List Operand) : LocalKeys :=
  values.foldl (fun (keys : LocalKeys) x =>
    if x.input.captured then keys else
    let roles := origin.elim {} fun row => x.supplied?.getD (originSpan row x.begin_ x.last.pos).2
    -- A wrapped parameter shields its argument from the private bare name,
    -- even when the argument has no marks.
    if roles.marks.isEmpty && roles.modules.isEmpty && x.key.front != '`' && x.key.front != '{' then keys
    else keys.insert x.key {roles with declared:=false}) {}

/-- Substitute text and preserve the scope of each selected token. -/
def markedText (src : String) (env : Substitution.Bindings) (keys : LocalKeys) (file : String)
    (statement? : Option (String × Nat) := none) :=
  let scope := {source:=src,keys : LocalRow}
  let row := Substitution.scan src env 0 0 ⟨"",{number := 0,fragment := statement?.map fun _ => scope}⟩
  let origin := {row.origin with file := some file, statement?, caller := env, fragment := some scope}
  let ts := (lex "" row.text 0).toOption.getD #[]
  let roles := ts.foldl (fun k t => tokenOrigin file k origin t (t.column-1)) {}
  (row.text,roles)

/-- Expand a default under the preceding parameters' final bindings, retaining
    the same private-name marks as an explicitly forwarded operand. -/
def markedDefault (src : String) (env : Substitution.Bindings) (keys : LocalKeys) (family : DeclarationFamily) :=
  markedText src env keys family.file family.statement?

def preceding (f : DeclarationFamily) (bindings : Substitution.Bindings) (name : String) :=
  let scope := f.locals.keys.foldl (·.erase ·) bindings
  f.parameters.foldl (fun e x => e.erase x.key) scope (start := f.parameters.findIdx (·.key == name))

def scopedArguments (u : Use) : Substitution.Bindings × LocalKeys :=
  u.omitted.foldl (fun (bindings,keys) (name,src) =>
    let env := preceding u.family bindings name
    let (value,roles) := markedDefault src env keys u.family
    (bindings.insert name value,keys.insert name roles)) (u.bindings,u.keys)

def bound (name : String) (family : DeclarationFamily) (args : List Operand) (origin : Option RowOrigin) : Use :=
  let keys := forwarded origin args
  let values := (args.filterMap Operand.capture?).toArray
  let omitted := args.filterMap fun x =>
    if !x.input.captured && x.begin_.pos == x.last.pos then some (x.key,x.text) else none
  let bindings := Std.HashMap.ofList (args.map fun x => (x.key,x.text))
  let u : Use := {name,family,bindings,keys,values,omitted}
  -- Fragment defaults must wait for capture and local names in the caller's scope.
  let final := if family.statements then (bindings,keys) else scopedArguments u
  {u with bindings := final.1, keys := final.2}

def applyTemplate (families : TemplateScope) (statements : Bool) (origin : Option RowOrigin)
    (name : Token) : Parse Use := do
  let some family := families.at? (← get).path origin name | syntaxError name s!"unknown declaration family '{name.text}'"
  if family.statements != statements then syntaxError name "template used in the wrong context"
  let args ← operands family.parameters origin
  return bound name.text family args origin

/-- Nested calls are reread before the statement parser annotates local
    places. Only a marked private root can supply a different spelling
    for a template name. The arguments keep their private identities. -/
def target (origin : Option RowOrigin) (name : Token) : Token :=
  match origin with
  | none => name
  | some row =>
    if row.fragment.isNone || !name.text.startsWith privateStem then name else
    let root := name.text.takeWhile (· != '.')
    match row.privateMark? name.column root with
    | some {width, spelling? := some key} =>
      {name with text := Source.labelName key ++ name.text.drop width}
    | _ => name

def call (families : TemplateScope) (statements : Bool) (origin : Option RowOrigin := none) : Parse Use := do
  expect (if statements then "expand" else "instantiate")
  applyTemplate families statements origin (target origin (← reference))

def application (path line : String) (number : Nat) (families : TemplateScope) (statements := false) :=
  readLine (call families statements) path line number

def invoke (path : String) (r : ExpandedRow) (fs : TemplateScope) (statements := true) :=
  let site := r.origin.atCall
  let origin := if site.file.isSome || site.fragment.isSome || !site.caller.isEmpty then some site else none
  readLine (call fs statements origin) path r.text r.origin.number

/-- Root positions are physical ordinals after declarations expand.
    Nested positions belong to their provider's ordered body. -/
structure Active where
  /-- Only statement fragments can introduce typed places before a colon. -/
  statements : Bool := true
  root : Nat
  parents : List ((String × Nat) × Nat) := []
  privateRoots : PrivateRoots := .pure {}

def Active.address (a : Active) (line : Nat) := line :: a.root :: a.parents.map Prod.snd

def Use.scoped (u : Use) (first : Nat) (active : Active) : Use :=
  let names := u.privateKeys
  if names.isEmpty then {u with privateRoots := active.privateRoots} else
    let address := (active.address first).map toString
    let stem := privateStem ++ String.intercalate "_" address ++ "_"
    let (bindings,keys) := Analysis.Indexed.foldlArray names (u.bindings,u.keys) fun (bindings,keys) i key =>
      let value := stem ++ toString i
      let spelling? := if active.statements then some (Family.unbraced key) else none
      let entry := {marks := [(0,{width := value.length,spelling?})],declared := active.statements : LocalKey}
      let env := bindings.insert key value
      let local_ := keys.insert key entry
      if active.statements then (env,local_) else
        -- Projection substitutes the value later, including inside names.
        let hole := "{" ++ Family.unbraced key ++ "}"
        (env.insert hole ("{" ++ value ++ "}"),local_.insert hole {marks := [(1,{width := value.length})]})
    let parent := active.privateRoots
    let privateRoots := Thunk.mk fun _ =>
      names.foldl (fun roots key => roots.insert (privateSymbol bindings[key]!)) parent.get
    {u with bindings,keys,privateRoots}

def Use.completed (u : Use) : Use :=
  let args := scopedArguments u
  {u with bindings := args.1, keys := args.2}

end Vive.Surface.Frame.DeclarationFamily
