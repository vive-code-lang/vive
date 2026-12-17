-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Surface.Frame.Family.Arguments
import Vive.Surface.Frame.Family.Block

/-! Resolve named invocations and fill defaults in lexical order. -/
namespace Vive.Surface.Frame.DeclarationFamily

/-- Substitute text and preserve the scope of each selected token. -/
def markedText (src : String) (env : Substitution.Bindings) (keys : LocalKeys)
    (family : DeclarationFamily) (role : RowRole) :=
  let file := family.file
  let statement? := family.statement?
  -- Only earlier inputs are visible when spelling and marking an operand.
  let scope := {source := src, keys := keys.filter fun key _ => env.contains key : LocalRow}
  let row := Substitution.scan src env 0 0 ⟨"",{number := 0,fragment := statement?.map fun _ => scope}⟩
  let origin := {row.origin with file := some file, statement?, caller := env, fragment := some scope, role}
  let ts := (lex "" row.text 0).toOption.getD #[]
  let roles := ts.foldl (fun k t => tokenOrigin file k origin t (t.column-1)) {}
  let roles := if !family.statements then roles else
    (Substitution.nameIssues src row).foldl (init := roles) fun kept bad =>
      ts.foldl (fun k t => if bad.includes t then
        bad.note family.definitionId k (t.column-1) else k) kept
  (row.text,roles)

def selectedKey (name : String) := "{" ++ Family.unbraced name ++ "}"

/-- A projected capture has a second spelling for use inside generated names. -/
@[inline] def exposeInput (bindings visible : Substitution.Bindings) (key : String) (selected : Bool) :=
  let scope := visible.insert key bindings[key]!
  if selected then
    let hole := selectedKey key
    scope.insert hole bindings[hole]!
  else scope

def preceding (f : DeclarationFamily) (bindings : Substitution.Bindings) (name : String) (projected := false) :=
  let stop := f.parameters.findIdx (·.key == name)
  f.parameters.foldl (fun e x => exposeInput bindings e x.key (projected && x.input.captured))
    (Std.HashMap.emptyWithCapacity stop) (stop := stop)

structure DefaultScope where
  bindings : Substitution.Bindings
  keys : LocalKeys
  values : Array Capture
  visible : Substitution.Bindings

def DefaultScope.fill (family : DeclarationFamily) (projected : Bool) (s : DefaultScope) (arg : DefaultInput) : DefaultScope :=
  let (value,roles) := markedText arg.source s.visible s.keys family .default
  match arg.captureIndex? with
  | none =>
    {s with
      bindings := s.bindings.insert arg.key value
      keys := s.keys.insert arg.key roles
      visible := s.visible.insert arg.key value}
  | some i =>
    {s with
      visible := exposeInput s.bindings s.visible arg.key projected
      values := s.values.modify i fun v => {v with supplied? := some (value,roles)}}

/-- The trailing arguments or one forwarding range select consecutive
    defaults. Each sees the initialized inputs that precede it. -/
def Use.completed (u : Use) (projected := false) : Use :=
  let visible := u.omitted.head?.elim u.bindings (fun d => preceding u.family u.bindings d.key projected)
  let s := u.omitted.foldl (DefaultScope.fill u.family projected) ⟨u.bindings,u.keys,u.values,visible⟩
  {u with bindings := s.bindings,keys := s.keys,values := s.values}

def collect (origin : Option RowOrigin) (u : Use) (x : Operand) : Use := Id.run do
  let bindings := u.bindings.insert x.key x.text
  let omitted := if x.begin_.pos == x.last.pos then
      ⟨x.key,x.text,if x.input.captured then some u.values.size else none⟩ :: u.omitted
    else u.omitted
  if let some v := x.capture? then return {u with bindings,omitted,values := u.values.push v}
  let roles := origin.elim {} fun row => x.supplied?.getD (originSpan row x.begin_ x.last.pos).2
  -- An empty role still identifies the caller. A private wrapped
  -- declaration with the same letters cannot supply its origin.
  let keys := u.keys.insert x.key {roles with declared := false}
  return {u with bindings,keys,omitted}

def bound (name : String) (family : DeclarationFamily) (args : List Operand) (origin : Option RowOrigin) : Use :=
  let raw := args.foldl (collect origin) {name,family,bindings := {}}
  let u := {raw with omitted := raw.omitted.reverse}
  -- Fragment defaults wait for capture and local names.
  if family.statements then u else u.completed

def Use.malformedDefault (u : Use) :=
  !u.family.statements && u.omitted.any fun d =>
    if !(d.source.contains '{' || d.source.contains '`') then false else
    let earlier := preceding u.family u.bindings d.key
    let visible := earlier.filter fun k _ => u.family.parameters.any fun p => p.key == k && !p.input.captured
    let row := Substitution.scan d.source visible 0 0 ⟨"",{number := 0}⟩
    (Substitution.nameIssues d.source row).any (!·.hyphen)

def applyTemplate (families : TemplateScope) (statements : Bool) (origin : Option RowOrigin)
    (name : Token) : Parse Use := do
  let some family := families.at? (← get).path origin name | syntaxError name s!"unknown declaration family '{name.text}'"
  if family.statements != statements then syntaxError name "template used in the wrong context"
  let args ← operands family.parameters origin
  let u := bound name.text family args origin
  if u.malformedDefault then syntaxError name "joined inputs must form one name"
  return u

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

end Vive.Surface.Frame.DeclarationFamily
