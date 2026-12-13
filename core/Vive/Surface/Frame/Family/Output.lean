-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Named
import Vive.Surface.Frame.Family.Render
import Vive.Source.LocalNames

/-! Emission of static copies and named instances. Loop bodies
    inherit the surrounding mode. Named instances use the mode in
    effect at their definition. -/
namespace Vive.Surface.Frame.FamilyOutput

abbrev Buffer := Array ExpandedRow

/-- The next selector reads the enclosing bindings in these physical
    rows. A literal name belongs to its provider. A substituted name
    inherits the lexical origin of the operand, even if spelled alike. -/
structure InstanceScope where
  values : Substitution.Bindings := {}
  keys : LocalKeys := {}
  source? : Option (ModuleSite × Array String) := none

def InstanceScope.ofUse (u : DeclarationFamily.Use) (line : Nat) : InstanceScope :=
  ⟨u.bindings,u.keys,some ({file := u.family.file,instance? := some line},u.family.body)⟩

@[inline] def InstanceScope.insert (s : InstanceScope) (key value : String) : InstanceScope :=
  {s with values := s.values.insert key value, keys := s.keys.erase key}

private def InstanceScope.authored? (s : InstanceScope) (owner : ModuleSite) (lines : Array String)
    (site : Site) : Option LocalKey :=
  let src := lines[site.sourceLine-1]!
  let start := (src.toSubstring.drop (site.sourceColumn-1)).startPos
  let part := Substitution.step src s.values start .bare
  if part.value?.isSome then s.keys.find? (src.extract start part.stop)
  else some {modules := [(0,owner)]}

def InstanceScope.input? (s : InstanceScope) (owner : ModuleSite) (lines : Array String)
    (argument? : Option String) (value : String) (site : Site) : Option LocalKey :=
  if let some name := argument? then
    (s.keys.find? name).map (·.slice (site.sourceColumn-1) value.length)
  else s.authored? owner lines site

/-- Identify the owner of each selector before substituting its name. -/
def InstanceScope.codes (env : InstanceScope) (codes : Codes) : Codes :=
  {codes with definition? := fun site => do
    let (owner,lines) ← env.source?
    let role ← env.authored? owner lines site
    let src ← role.modules.lookup 0
    codes.declaration? src.file}

def InstanceScope.rowKeys (s : InstanceScope) (file : ModuleSite) (lines : Array String)
    (arg? : Option String) (sites : RowSites) (terms : List (String × String)) : LocalKeys :=
  terms.foldl (fun keys (k,v) =>
    match sites[k]?.bind (s.input? file lines arg? v) with
    | some role => keys.insert k role
    | none => keys.erase k) s.keys

structure RowSelection where
  scope : InstanceScope
  family : Family
  source? : Option (ModuleSite × Array String)

/-- Catalog roles ignore the cell values. Bind their field names once,
    skipping placeholders and shadowing inherited keys as for any row. -/
@[inline] def InstanceScope.plan (s : InstanceScope) (family : Family) (rows : Array String) : RowSelection :=
  let keys := match s.source?, family.sites with
    | some (file,lines), .common sites =>
      s.rowKeys file lines none sites (Substitution.columns family.names family.names)
    | _, _ => s.keys
  ⟨{s with keys},family,s.source?.map fun (file,_) => (file,rows)⟩

def InstanceScope.selection (s : InstanceScope) (b : StaticBlock) :=
  s.plan b.family b.body.rows

@[inline] def RowSelection.select (p : RowSelection) (row : Array String × Nat) : InstanceScope :=
  let s := p.scope
  let terms := Substitution.columns p.family.names row.1
  let keys := match s.source?, p.family.sites with
    | some (file,lines), .cells rows => s.rowKeys file lines p.family.argument? (rows[row.2]?.getD {}) terms
    | _, _ => s.keys
  ⟨s.values.insertMany terms,keys,p.source?⟩

def InstanceScope.record (s : InstanceScope) (path src : String) (r : ExpandedRow) :=
  let fragment := if s.keys.isEmpty then none else some {source:=src, keys:=s.keys : LocalRow}
  {r with origin := {r.origin with file := some path, fragment, instance? := s.source?.bind (·.1.instance?)}}

@[inline] def InstanceScope.locate (scope : InstanceScope) (r : ExpandedRow) :=
  match scope.source? with
  | none => r
  | some (file,lines) => scope.record file.file lines[r.origin.number-1]! r

def beginFamily (line : Nat) (f : DeclarationFamily) : ExpandedRow :=
  ⟨"namespace",{number := line, boundary := .family f.arithmetic f.definitionId f.roles}⟩

def enter (number : Nat) : ExpandedRow := ⟨"namespace",{number}⟩

def dedent (number : Nat) : ExpandedRow :=
  ⟨Source.Bodies.namespaceEnd,{number,boundary:=.dedent}⟩

@[specialize] def copy (render : Nat → Except String ExpandedRow) (i : Nat) : Nat → Buffer → Except String Buffer
  | 0, s => .ok s
  | remaining+1, s => do copy render (i+1) remaining (s.push (← render i))

def named (u : DeclarationFamily.Use) (line : Nat) (s : Buffer) : Except String Buffer := do
  let initial := s.push (beginFamily line u.family)
  let rows ← copy (fun j => u.family.expandRow j u.bindings "" u.keys u.privateRoots (some line)) 0 u.family.body.size initial
  return rows.push (dedent line)

def selected (path : String) (b : StaticBlock) (s : Buffer) :=
  let number := b.body.first+1
  b.family.rows.foldlM (init:=s) fun out vs => do
    let env := Substitution.environment b.family.names vs
    let rows ← copy (fun j => b.body.expandRow path j env) 0 b.body.rows.size (out.push (enter number))
    return rows.push (dedent number)

end Vive.Surface.Frame.FamilyOutput
