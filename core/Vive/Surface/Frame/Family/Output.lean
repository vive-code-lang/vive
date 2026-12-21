-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Surface.Frame.Family.Named
import Vive.Surface.Frame.Family.Render
import Vive.Source.LocalNames

/-! Emission of static copies and named instances. Loop bodies
    inherit the surrounding mode. Named instances use the mode in
    effect at their definition. -/
namespace Vive.Surface.Frame.FamilyOutput

abbrev Buffer := Array ExpandedRow

/-- Declarations have a single provider. Expanded fragment operands
    can each have their own provider, even on the same physical row. -/
inductive RowAuthor where
  | declaration (owner : ModuleSite) (first : Nat)
  | fragment (sites : Array RowOrigin)

@[inline] def RowAuthor.at? (author : RowAuthor) (site : Site) : Option ModuleSite :=
  match author with
  | .declaration owner _ => some owner
  | .fragment sites => ownerAt? sites site

/-- The next selector reads the enclosing bindings in these physical
    rows. A literal name belongs to its provider. A substituted name
    inherits the lexical origin of the operand, even if spelled alike. -/
structure InstanceScope where
  values : Substitution.Bindings := {}
  keys : LocalKeys := {}
  source? : Option (RowAuthor × Array String) := none

def InstanceScope.ofUse (u : DeclarationFamily.Use) (site : FamilyInstance) : InstanceScope :=
  ⟨u.bindings,u.keys,some (.declaration {file := u.family.file,instance? := some site} 1,u.family.body)⟩

@[inline] def InstanceScope.insert (s : InstanceScope) (key value : String) : InstanceScope :=
  {s with values := s.values.insert key value, keys := s.keys.erase key}

private def RowAuthor.line (owner : RowAuthor) (site : Site) :=
  site.sourceLine - match owner with | .declaration _ n => n | .fragment _ => 1

/-- The selector can span multiple lines. Cache the first one when it
    needs a UTF-8 walk. Other sites keep their own literal spelling. -/
abbrev SelectorLine := Option ((text : String) × SourcePositions text)

private def selectorLine (file : RowAuthor) (lines : Array String) (rows : Array (Array (String × CellSite))) :
    SelectorLine := do
  let row ← rows[0]?
  let (_,cell) ← row[0]?
  let text ← lines[file.line cell.toSite]?
  let cache ← SourcePositions.build text
  return ⟨text,some cache⟩

@[inline] private def SelectorLine.positions (line : SelectorLine) (src : String) : SourcePositions src := do
  let ⟨text,cache⟩ ← line
  if h : text = src then h ▸ cache else none

def RowAuthor.key? (owner : RowAuthor) (site : Site) : Option LocalKey :=
  (owner.at? site).map fun src => {modules := [(site.ordinal,src)]}

def InstanceScope.authored? (s : InstanceScope) (owner : RowAuthor) (lines : Array String)
    (site : Site) (line : SelectorLine := none) : Option LocalKey := Id.run do
  unless s.values.isEmpty do
    let src := lines[owner.line site]!
    let start := ((line.positions src).suffix (site.sourceColumn-1)).startPos
    let part := Substitution.step src s.values start .bare
    if part.value?.isSome then return s.keys.find? (src.extract start part.stop)
  return owner.key? site

/-- Identify the owner of each selector before substituting its name. -/
@[inline] def InstanceScope.codes (env : InstanceScope) (codes : Codes) : Codes :=
  let {declaration?,..} := codes
  let owner? := fun site => do
    let (owner,lines) ← env.source?
    let role ← env.authored? owner lines site
    role.modules.lookup site.ordinal
  {codes with owner?,definition? := fun site => (owner? site).bind fun src => declaration? src.file}

@[inline] def bindKey (keys : LocalKeys) (k : String) : Option LocalKey → LocalKeys
  | some role => keys.insert k role
  | none => keys.erase k

/-- An index or record opening may come from a different module than
    the root. Keep its owner at the offset used by the rendered row. -/
def InstanceScope.cellKey? (s : InstanceScope) (file : RowAuthor) (lines : Array String)
    (arg : Option String) (v : String) (cell : CellSite) (line : SelectorLine) : Option LocalKey := Id.run do
  let authored (site : Site) := s.authored? file lines site line
  let source := arg.bind s.keys.find?
  let mut key := if arg.isSome then source.map (·.slice (cell.sourceColumn-1) v.length) else authored cell.toSite
  -- Read one token in the original argument without slicing its other marks.
  let owner? (site : Site) :=
    if arg.isNone then (authored site).bind (·.modules.lookup site.ordinal)
    else if site.ordinal < v.length then source.bind (·.modules.lookup (site.sourceColumn-1+site.ordinal))
    else none
  if let some positions := cell.indices? then
    -- The root operand may already contain an index. Match the
    -- remaining sites from the last bracket back toward the root.
    let mut stop := v.length
    for part in (v.splitOn "[").reverse, site in positions.reverse do
      let offset := stop - part.length
      let index := offset + (part.startsWith "@").toNat
      -- A shortened index may put a caller operand on an old provider mark.
      key := key.map fun k => {k with modules := k.modules.filter (·.1 != index)}
      if let some owner := owner? site.toSite then
        let prior := key.getD {}
        key := some {prior with modules := (index,owner) :: prior.modules}
      stop := offset - 1
  let .opening site := cell.role | return key
  let some owner := owner? site | return key
  let root := key.getD {}
  -- A declaration loop reads the binding directly. A generated statement
  -- reads the `..` token in the rendered spelling of `Type(..)`.
  return some {root with opening? := some owner,modules := (v.length - 3,owner) :: root.modules}

def labelKey (key : LocalKey) : LocalKey :=
  key.opening?.elim key fun owner => {modules := [(0,owner)]}

/-- Bind each literal cell and the lexical owner of its spelling together. -/
def InstanceScope.cellRow (s : InstanceScope) (family : Family) (file : RowAuthor) (lines : Array String)
    (line : SelectorLine) (values : Array String) (i : Nat) : Substitution.Bindings × LocalKeys :=
  let sites := family.origins i
  Substitution.foldColumns family.names values (s.values,s.keys) fun (env,keys) k v =>
    let role := (sites.get? k).bind fun cell => s.cellKey? file lines family.argument? v cell line
    (env.insert k v,bindKey keys k role)

/-- Catalogs supply labels in the lexical scope of the loop. An inline
    list can instead name an operand in the caller's scope. -/
def InstanceScope.catalogKeys (s : InstanceScope) (file : RowAuthor) (lines : Array String) (supplied : Bool)
    (selector? : Option CellSite) (index : Option String) (names : Array String) : LocalKeys :=
  let role := selector?.bind fun cell =>
    if supplied then (s.authored? file lines cell.toSite).map labelKey else file.key? cell.toSite
  names.foldl (init := s.keys) fun keys k =>
    if k == "_" then keys else bindKey keys k (if index == some k then none else role)

structure RowSelection where
  family : Family
  select : Array String → Nat → InstanceScope

/-- Share the catalog bindings or the literal selector’s source positions
    across the rows. Each row supplies its own values. -/
@[inline] def InstanceScope.plan (s : InstanceScope) (family : Family) (rows : Array String) : RowSelection :=
  let source := s.source?.map fun (file,_) => (file,rows)
  let bind (keys : LocalKeys) (values : Array String) (_ : Nat) : InstanceScope :=
    ⟨Substitution.addColumns s.values family.names values,keys,source⟩
  ⟨family, match s.source?, family.sites with
    | some (file,lines), .common site index => bind (s.catalogKeys file lines family.catalogSupplied site index family.names)
    | some (file,lines), .cells _ cells _ =>
      let line := selectorLine file lines cells
      fun values i =>
        let (env,keys) := s.cellRow family file lines line values i
        ⟨env,keys,source⟩
    | _, _ => bind s.keys⟩

def InstanceScope.author? (s : InstanceScope) :=
  match s.source? with | some (.declaration d _,_) => some d | _ => none

/-- Visit each row in order with its own lexical bindings. -/
@[inline] abbrev RowSelection.foldM (p : RowSelection) (start : σ) (step : σ → InstanceScope → Except String σ) :=
  Analysis.Indexed.foldlArrayM p.family.rows start fun acc i row => step acc (p.select row i)

def InstanceScope.record (s : InstanceScope) (path src : String) (r : ExpandedRow) :=
  -- Selecting a declaration changes its keys, not the worker sites
  -- recorded against the original row before substitution.
  let fragment := some (match r.origin.fragment with
    | some row => {row with keys := s.keys}
    | none => {source := src,keys := s.keys})
  let instance? := s.author?.bind (·.instance?)
  {r with origin := {r.origin with file := some path, fragment, instance?}}

@[inline] def InstanceScope.locate (scope : InstanceScope) (r : ExpandedRow) :=
  match scope.source? with
  | some (.declaration file first,lines) => scope.record file.file lines[r.origin.number-first]! r
  | some (.fragment _,_) =>
    let fragment := r.origin.fragment.map fun (entry : LocalRow) => {entry with keys := scope.keys}
    {r with origin := {r.origin with fragment}}
  | none => r

def beginFamily (line : Nat) (f : DeclarationFamily) : ExpandedRow :=
  ⟨"namespace",{number := line, boundary := .family f.arithmetic f.definitionId f.roles}⟩

def enter (number : Nat) : ExpandedRow := ⟨"namespace",{number}⟩

def dedent (number : Nat) : ExpandedRow :=
  ⟨Source.Bodies.namespaceEnd,{number,boundary:=.dedent}⟩

@[specialize] def copy (render : Nat → Except String ExpandedRow) (i : Nat) : Nat → Buffer → Except String Buffer
  | 0, s => .ok s
  | remaining+1, s => do copy render (i+1) remaining (s.push (← render i))

def named (u : DeclarationFamily.Use) (site : FamilyInstance) (s : Buffer) : Except String Buffer := do
  let initial := s.push (beginFamily site.line u.family)
  let rows ← copy (fun j => u.family.expandRow j u.bindings "" u.keys u.privateRoots (some site)) 0 u.family.body.size initial
  return rows.push (dedent site.line)

def selected (path : String) (b : StaticBlock) (s : Buffer) :=
  let number := b.body.first+1
  b.family.rows.foldlM (init:=s) fun out vs => do
    let env := Substitution.environment b.family.names vs
    let rows ← copy (fun j => b.body.expandRow path j env) 0 b.body.rows.size (out.push (enter number))
    return rows.push (dedent number)

end Vive.Surface.Frame.FamilyOutput
