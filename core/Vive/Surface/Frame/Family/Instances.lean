-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Output
import Vive.Surface.Frame.Family.Invocation
import Vive.Surface.Frame.Family.Projection
import Vive.Analysis.ResultOrder

namespace Vive.Surface.Frame.FamilyOutput
open scoped Vive.Analysis.ResultOrder

def directive (body : FamilyBody) (mask : Nat → Bool) (i : Nat) : Substring :=
  if mask (body.first+i+1) || body.literal.val.operands.contains i then "".toSubstring else (body.rows[i]!).toSubstring.drop body.indent

/-- Use the same authored margins and assembly spans as the writer.
    An assembly leaf can supply selectors to a fragment that opens its
    instruction block later. Only module loops may instantiate families. -/
def needsSelection (body : FamilyBody) (mask : Nat → Bool) (applications : Bool) : Bool := Id.run do
  for i in [:body.rows.size] do
    let row := directive body mask i
    if (applications && FamilyDirective.applies row) || Source.Bodies.isNamespace row || FamilyDirective.control row ||
        (FamilyAssembly.leafEnd? body.rows i row).isSome then return true
  return false

/-- An instantiation emits its declaration instead of the entire call. -/
def afterRow (head : Substring) (body : FamilyBody) (i : Nat) :=
  if FamilyDirective.applies head then FamilyBody.groupEnd body.rows i else i+1

def composed (mask : Nat → Bool) (b : StaticBlock) := needsSelection b.body mask true

/-- Sibling blocks and copies of a table share one deindented view. -/
def relativeRows (body : FamilyBody) := Thunk.mk fun _ => body.rows.map fun row => row.drop (min body.indent (FamilyBody.padding row))

def readBody (path : String) (body : FamilyBody) (lines : Thunk (Array String))
    (first : Nat) : Except String FamilyBody := do
  let origin := fun n => some ({number := body.first+n, changes := [⟨0,body.indent,0⟩]} : RowOrigin)
  let part ← (FamilyBody.read path lines.get first).mapError (LocatedMessage.locate origin (some path))
  let indent := body.indent + part.indent
  return {
    first := body.first+part.first,stop := body.first+part.stop,indent,
    rows := (body.rows.extract part.first part.stop).map (FamilyBody.visible indent)}

/-- The next selector reads the enclosing bindings in these physical
    rows. A literal name belongs to its provider. A substituted name
    inherits the lexical origin of the operand, even if spelled alike. -/
structure InstanceScope where
  values : Substitution.Bindings := {}
  keys : LocalKeys := {}
  source? : Option (ModuleSite × Array String) := none

def InstanceScope.ofUse (u : DeclarationFamily.Use) (line : Nat) : InstanceScope :=
  ⟨u.bindings,u.keys,some ({file := u.family.file,instance? := some line},u.family.body)⟩

def InstanceScope.insert (s : InstanceScope) (key value : String) : InstanceScope :=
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
def InstanceScope.selection (s : InstanceScope) (b : StaticBlock) : RowSelection :=
  let keys := match s.source?, b.family.sites with
    | some (file,lines), .common sites =>
      s.rowKeys file lines none sites (Substitution.columns b.family.names b.family.names)
    | _, _ => s.keys
  ⟨{s with keys},b.family,s.source?.map fun (file,_) => (file,b.body.rows)⟩

def RowSelection.select (p : RowSelection) (row : Array String × Nat) : InstanceScope :=
  let s := p.scope
  let terms := Substitution.columns p.family.names row.1
  let keys := match s.source?, p.family.sites with
    | some (file,lines), .cells rows => s.rowKeys file lines p.family.argument? (rows[row.2]?.getD {}) terms
    | _, _ => s.keys
  ⟨s.values.insertMany terms,keys,p.source?⟩

def InstanceScope.record (s : InstanceScope) (path src : String) (r : ExpandedRow) :=
  let fragment := if s.keys.isEmpty then none else some {source:=src, keys:=s.keys : LocalRow}
  {r with origin := {r.origin with file := some path, fragment, instance? := s.source?.bind (·.1.instance?)}}

/-- Declaration loops share collection lookup and binder shadowing. At module
    scope a row may instantiate a named family. Inside the family each rendered
    declaration belongs to the defining source and can contain further loops. -/
structure Writer where
  codes : Codes
  path : String
  mask : Nat → Bool
  put : Substring → FamilyBody → InstanceScope → Nat → Buffer → Except String Buffer
  check : FamilyBody → Except String Unit := fun _ => pure ()
  site : Option Nat := none

structure BodyView where
  header : Nat → CodeProjection.Header
  child : Nat → Except String FamilyBody

/-- Copies share headers and validated child blocks at their original
    margins. Read each child on first use. Row bindings remain separate. -/
def bodyView (w : Writer) (body : FamilyBody) (repeated := false) : BodyView :=
  let lines := relativeRows body
  let child := fun i => do
    let part ← readBody w.path body lines i
    w.check part
    return part
  if repeated then
    let headers := Thunk.mk fun _ => CodeProjection.headers w.path body.rows 0 body.rows.size
    let children := Thunk.mk fun _ =>
      CodeProjection.RowIndex.of (fun i => Thunk.mk fun _ => child i) 0 body.rows.size
    ⟨CodeProjection.RowIndex.deferred headers,CodeProjection.RowIndex.value children⟩
  else ⟨CodeProjection.readHeader w.path body.rows,child⟩

def BodyView.nested (v : BodyView) (first : Nat) (f : Family) : Except String StaticBlock := do
  return ⟨f,← v.child first⟩

/-- A namespace renders its body once without introducing a template binding. -/
def once : Family := {names := #[],rows := #[#[]]}

/-- A selected declaration block owns its settings even when a column
    supplies the directive keyword. -/
def Writer.groupSite? (w : Writer) (body : FamilyBody) :=
  if body.rows.isEmpty then none else some (w.site.getD (body.first+1))

/-- Only examine directives at this declaration margin. Use the original
    physical rows for header columns and multiline tables. -/
def Writer.action (w : Writer) (head : Substring) (body : FamilyBody) (env : InstanceScope)
    (i : Nat) (previous : Option Bool) (read := CodeProjection.readHeader w.path body.rows) :
    Except String (Option (Nat × FamilyDirective.Action)) :=
  if Source.Bodies.isNamespace head then .ok (some (i+1, .rows once none))
  else if FamilyDirective.starts head "static" then
    let origin := fun n => some ({number:=body.first+n} : RowOrigin)
    (CodeProjection.action (env.codes w.codes) w.path body.rows i env.values previous read).mapError
      (LocatedMessage.locate origin (some w.path))
  else .ok none

def Writer.assembly (w : Writer) (body : FamilyBody) (env : InstanceScope) (i stop : Nat) :=
  FamilyAssembly.leafUse w.path body.rows i stop w.codes (body.first+i+1) body.indent env.values

mutual
  def copyRows (w : Writer) (body : FamilyBody) (view : BodyView)
      (env : InstanceScope) (site? : Option Nat) (out : Buffer) : Except String Buffer := do
    let some n := site? | selectionRows w body view env 0 out none
    let rows ← selectionRows w body view env 0 (out.push (enter n)) none
    return rows.push (dedent n)
  partial_fixpoint

  def selections (w : Writer)
      (b : StaticBlock) (parent : InstanceScope) (out : Buffer) : Except String Buffer :=
    let view := bodyView w b.body (b.family.rows.size > 1)
    let site? := w.groupSite? b.body
    let selection := parent.selection b
    b.family.rows.zipIdx.foldlM (init := out) fun s row =>
      let env := selection.select row
      copyRows w b.body view env site? s
  partial_fixpoint

  def selectionRows (w : Writer)
      (body : FamilyBody) (view : BodyView) (env : InstanceScope) (i : Nat) (out : Buffer)
      (previous : Option Bool) : Except String Buffer := do
    if i ≥ body.rows.size then return out
    let head := directive body w.mask i
    match ← w.action head body env i previous view.header with
    | none =>
      match FamilyAssembly.leafEnd? body.rows i head with
      | some stop =>
        let rows ← FamilyAssembly.render (w.assembly body env i stop) ""
        selectionRows w body view env stop (rows.foldl Array.push out) none
      | none =>
        let next ← w.put head body env i out
        selectionRows w body view env (afterRow head body i) next (previous.filter fun _ => !FamilyBody.content body.rows[i]!)
    | some (stop, .binding key value) =>
      selectionRows w body view (env.insert key value) stop out none
    | some (first, .rows f test) =>
      let sub ← view.nested first f
      let group := Source.Bodies.isNamespace head
      let start ← if group then w.put head body env i out else pure out
      let result ← selections w sub env start
      let number := w.site.getD (body.first+i+1)
      let result := if group then result.push (dedent number) else result
      selectionRows w body view env (sub.body.stop-body.first) result test
  partial_fixpoint
end

def declarationBody (f : DeclarationFamily) : FamilyBody :=
  let first := f.firstLine-1
  ⟨first, first+f.body.size, f.indent, f.body, f.literal⟩

/-- A static declaration needs the collection prefix from its use site. -/
def needsCollections (u : DeclarationFamily.Use) :=
  needsSelection (declarationBody u.family) (fun _ => false) false

def namedSelection (codes : Codes) (u : DeclarationFamily.Use) (line : Nat) (out : Buffer) :
    Except String Buffer := do
  let f := u.family
  let body := declarationBody f
  let writer : Writer := {
    codes, path := f.file, mask := fun _ => false, check := Collection.validate f.file, site := some line
    put := fun _ body env i s => do
      let row ← body.expandRow f.file i env.values
      return s.push (env.record f.file body.rows[i]! row)}
  let rows ← selectionRows writer body (bodyView writer body) (InstanceScope.ofUse u line) 0
    (out.push (beginFamily line f)) none
  return rows.push (dedent line)

def callRow (body : FamilyBody) (path : String) (env : InstanceScope) (i : Nat) (r : ExpandedRow) :
    Except String ExpandedRow := do
  let size := FamilyBody.groupEnd body.rows i - (i+1)
  let rows ← copy (fun j => body.expandRow path j env.values) (i+1) size #[]
  let tail := FamilyFragment.Invocation.following rows.toList (Source.Rows.nesting r.text.toSubstring 0)
  return FamilyFragment.Invocation.joined r tail

def emit (codes : Codes) (path : String) (fs : TemplateScope) (head : Substring)
    (body : FamilyBody) (env : InstanceScope) (i : Nat) (out : Buffer) : Except String Buffer := do
  let row ← body.expandRow path i env.values
  if FamilyDirective.applies head then
    let row ← callRow body path env i row
    let number := body.first+i+1
    let use ← (DeclarationFamily.invoke path row fs false).mapError
      (LocatedMessage.locate (fun _ => some row.origin) (some path))
    if needsCollections use then namedSelection codes use number out else named use number out
  else return out.push row

def instances (codes : Codes) (path : String) (fs : TemplateScope) (mask : Nat → Bool)
    (b : StaticBlock) (parent : InstanceScope) (out : Buffer) : Except String Buffer :=
  selections {codes,path,mask,put := emit codes path fs} b parent out

end Vive.Surface.Frame.FamilyOutput
