-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Output
import Vive.Surface.Frame.Family.Invocation
import Vive.Surface.Frame.Family.Projection
import Vive.Analysis.ResultOrder

namespace Vive.Surface.Frame

def hasCodeLookup (line : Substring) : Bool :=
  Source.codesHead line &&
    ((Source.codeParts (Source.catalogWords line)).1.drop 2).contains "lookup"

namespace FamilyOutput
open scoped Vive.Analysis.ResultOrder

def catalogDirective (row : Substring) := Source.projectedCollection row || hasCodeLookup row

def directive (body : FamilyBody) (mask : Nat → Bool) (i : Nat) : Substring :=
  if mask (body.first+i+1) || body.literal.val.operands.contains i then "".toSubstring else (body.rows[i]!).toSubstring.drop body.indent

/-- A supplied group or lookup keyword can select a declaration
    after the surrounding family or loop binds its cells. -/
def suppliedCatalog (head : Substring) (bound : String → Bool) : Bool := Id.run do
  if head.isEmpty || head.front.isWhitespace then return false
  let bare := Source.RowHead.bare head
  let word := fun (s : Substring) => (s.takeWhile (!·.isWhitespace)).toString
  let supplied := fun (k : String) => k.contains '{' || bound k
  let key := word bare
  if supplied key || (head.startPos != bare.startPos && bound "pub") then return true
  if key == "codes" then
    return (((Source.catalogTokens head).drop 2).takeWhile (· != "=")).any supplied
  return (Source.RowHead.after? bare "static").any fun next => supplied (word next)

/-- Use the same authored margins and assembly spans as the writer.
    An assembly leaf can supply selectors to a fragment that opens its
    instruction block later. Only module loops may instantiate families. -/
@[inline] def needsSelection (body : FamilyBody) (mask : Nat → Bool) (applications : Bool) (bound : String → Bool) : Bool := Id.run do
  for i in [:body.rows.size] do
    let row := directive body mask i
    if (applications && FamilyDirective.applies row) || Source.Bodies.isNamespace row || FamilyDirective.control row ||
        catalogDirective row || suppliedCatalog row bound || (FamilyAssembly.leafEnd? body.rows i row).isSome then return true
  return false

def catalogEnd (body : FamilyBody) (i : Nat) :=
  FamilyBody.nextStart body.rows (fun row =>
    Source.Rows.topLevel (row.toSubstring.drop (min body.indent (FamilyBody.padding row)))) (i+1)

/-- An instantiation emits its declaration instead of the entire call. -/
def afterRow (head : Substring) (body : FamilyBody) (i : Nat) :=
  if FamilyDirective.applies head then FamilyBody.groupEnd body.rows i else i+1

def composed (mask : Nat → Bool) (b : StaticBlock) := needsSelection b.body mask true b.family.names.contains

/-- Sibling blocks and copies of a table share one deindented view. -/
def relativeRows (body : FamilyBody) := Thunk.mk fun _ => body.rows.map fun row => row.drop (min body.indent (FamilyBody.padding row))

def readBody (path : String) (body : FamilyBody) (lines : Thunk (Array String))
    (first : Nat) : Except String FamilyBody := do
  let origin := fun n => some ({number := body.first+n, changes := [⟨0,body.indent,0⟩]} : RowOrigin)
  let part ← (FamilyBody.read path lines.get first).mapError (LocatedMessage.locate origin (some path))
  let indent := body.indent + part.indent
  return {
    first := body.first+part.first,stop := body.first+part.stop,indent,
    -- Worker sites count bytes from the end of the row. Changing a
    -- margin preserves them, including the parent's supplied tokens.
    workers := .mk fun _ => body.workers.get.extract part.first part.stop,
    rows := (body.rows.extract part.first part.stop).map (FamilyBody.visible indent)}

/-- Declaration loops share collection lookup and binder shadowing. At module
    scope a row may instantiate a named family. Inside the family each rendered
    declaration belongs to the defining source and can contain further loops. -/
structure Writer where
  root : String
  templates : TemplateScope
  codes : Codes
  path : String
  mask : Nat → Bool
  put : Codes → Substring → FamilyBody → InstanceScope → Nat → Buffer → Except String Buffer
  check : FamilyBody → Except String Unit := fun _ => pure ()
  instance? : Option FamilyInstance := none

def Writer.site (w : Writer) := w.instance?.map (·.line)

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

/-- Enclose every emitted block, even when a cell supplies its settings.
    Remove the opener if the visit emitted nothing. -/
@[inline] def closeCopy (n start : Nat) (out : Buffer) :=
  if out.size == start then out.pop else out.push (dedent n)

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

def Writer.relocate (w : Writer) (start : Nat) (o : RowOrigin) :=
  {o with number := start + o.number, file := some w.path, instance? := w.instance?}

def Writer.projected (w : Writer) (body : FamilyBody) (env : InstanceScope) (i : Nat) (header r : ExpandedRow) :=
  let origin := w.relocate (body.first+i) r.origin
  let role := if r.origin.number == 1 && Source.codesHead r.text.toSubstring then
    FamilyColumns.single (env.record w.path body.rows[i]! header)
    else origin.role
  {r with origin := {origin with role}}

structure CatalogView where
  head : Substring
  row : Thunk (Except String ExpandedRow)

/-- Dispatch a supplied catalog on the same row its generator reads.
    Other directives keep their authored spelling and positions. -/
def Writer.catalogView (w : Writer) (body : FamilyBody) (env : InstanceScope) (i : Nat)
    (raw := directive body w.mask i) : CatalogView :=
  let row := Thunk.mk fun _ => body.expandRow w.path i env.values
  let head := Id.run do
    if suppliedCatalog raw env.values.contains then
      if let .ok header := row.get then
        let text := header.text.toSubstring
        let bare := Source.RowHead.bare text
        let kind := (Source.RowHead.after? bare "static").getD bare
        if Source.RowHead.anyWord kind ["codes","table"] then return text
    return raw
  ⟨head,row⟩

/-- Bind the header once. Keep each member selector in its original
    row scope and return every lookup and member at its authored site. -/
def Writer.project (w : Writer) (body : FamilyBody) (env : InstanceScope) (i stop : Nat)
    (input := w.catalogView body env i) : Except String Buffer := do
  let header ← input.row.get
  let lines := (body.rows.extract i stop).set! 0 header.text
  let scope := {env with source? := env.source?.map fun entry => (entry.1,lines)}
  let shift := w.relocate (body.first+i)
  let group ← CodeProjection.expand w.root lines 0 #[] {groups := w.codes} w.templates scope shift
  return group.rows.map (w.projected body env i header)

/-- Render an ordinary lookup's literal vocabulary in its enclosing
    bindings. Only the heading emits the lookup program. -/
def Writer.catalog (w : Writer) (body : FamilyBody) (env : InstanceScope) (i stop : Nat)
    (input := w.catalogView body env i) : Except String Buffer := do
  unless hasCodeLookup input.head do return ← w.project body env i stop input
  let render := fun j source => do
    let row ← source
    return env.record w.path body.rows[j]! row
  let header ← render i input.row.get
  let members ← copy (fun j => render j (body.expandRow w.path j env.values)) (i+1) (stop-(i+1)) #[]
  let source := #[header] ++ members
  let siteOf := fun n => source[n-1]?.map (·.origin)
  let labels ← (CodeLookup.expand w.root (source.map (·.text)) 0).mapError (LocatedMessage.locate siteOf (some w.root))
  return (labels.map fun text => w.projected body env i header ⟨text,{number := 1}⟩) ++ members

def Writer.assembly (w : Writer) (body : FamilyBody) (env : InstanceScope) (i stop : Nat) :=
  FamilyAssembly.leafUse w.path body.rows i stop w.codes (body.first+i+1) body.indent env

/-- Copies and nested directives share the output already rendered.
    Each selector indexes only the rows since the preceding read. -/
structure State where
  rows : Buffer := #[]
  books : CodeProjection.Prefix

/-- A repeated call keeps its caller's bindings and starts a new set of siblings. -/
def State.start (codes : Codes) : State :=
  {books := {groups := {codes with enclosingProducts? := some codes.products,issued := .pure {}}}}

/-- Opening or closing a namespace changes the aligned cursor without
    issuing a name. Closing an empty copy removes its opener. -/
@[inline] def State.boundary (s : State) (edit : Buffer → Buffer) : State :=
  let p := s.books
  let aligned := p.stop == s.rows.size
  let rows := edit s.rows
  let stop := if aligned then rows.size else p.stop
  let region := if aligned then .declarations else p.region
  ⟨rows,{p with stop,region}⟩

@[inline] def State.push (s : State) (r : ExpandedRow) := s.boundary (·.push r)

def State.read (s : State) (path : String) (head : Substring) (view : BodyView) (i : Nat)
    (catalog := catalogDirective head) :=
  if s.books.stop < s.rows.size && (catalog || FamilyDirective.control head && (view.header i).readsBooks ||
      FamilyDirective.applies head || Source.RowHead.begins head ["asm"]) then
    s.books.advance path s.rows
  else .ok s.books

@[inline] def Writer.atBooks (w : Writer) (books : CodeProjection.Prefix) := {w with codes := books.codes}

mutual
  def copyRows (w : Writer) (body : FamilyBody) (view : BodyView)
      (env : InstanceScope) (n : Nat) (out : State) : Except String State := do
    let start := out.rows.size + 1
    let rows ← selectionRows w body view env 0 (out.push (enter n)) none
    return rows.boundary (closeCopy n start)
  partial_fixpoint

  def selections (w : Writer)
      (b : StaticBlock) (parent : InstanceScope) (out : State) : Except String State :=
    let view := bodyView w b.body (b.family.rows.size > 1)
    let n := w.site.getD (b.body.first+1)
    (parent.selection b).foldM out fun s env => copyRows w b.body view env n s
  partial_fixpoint

  def selectionRows (w : Writer)
      (body : FamilyBody) (view : BodyView) (env : InstanceScope) (i : Nat) (out : State)
      (previous : Option Bool) : Except String State := do
    if i ≥ body.rows.size then return out
    let head := directive body w.mask i
    let input := w.catalogView body env i head
    let catalog := catalogDirective input.head
    let books ← out.read w.root input.head view i catalog
    let out := {out with books}
    let scope := w.atBooks books
    match ← scope.action head body env i previous view.header with
    | none =>
      match FamilyAssembly.leafEnd? body.rows i head with
      | some stop =>
        let rows ← FamilyAssembly.render (scope.assembly body env i stop) ""
        selectionRows w body view env stop {out with rows := rows.foldl Array.push out.rows} none
      | none =>
        if catalog then
          let stop := catalogEnd body i
          let rows ← scope.catalog body env i stop input
          selectionRows w body view env stop ⟨out.rows ++ rows,books.publish w.root rows⟩ none
        else
          let next ← w.put scope.codes head body env i out.rows
          selectionRows w body view env (afterRow head body i) ⟨next,books.emitted w.root next⟩ (previous.filter fun _ => !FamilyBody.content body.rows[i]!)
    | some (stop, .binding key value) =>
      selectionRows w body view (env.insert key value) stop out none
    | some (first, .rows f test) =>
      let sub ← view.nested first f
      let group := Source.Bodies.isNamespace head
      let start ← if group then w.put scope.codes head body env i out.rows else pure out.rows
      let result ← selections w sub env {out with rows := start}
      let number := w.site.getD (body.first+i+1)
      let result := if group then result.push (dedent number) else result
      selectionRows w body view env (sub.body.stop-body.first) result test
  partial_fixpoint
end

def declarationBody (f : DeclarationFamily) : FamilyBody :=
  let first := f.firstLine-1
  ⟨first, first+f.body.size, f.indent, f.body, f.literal.forMode false, .pure f.locals.workers⟩

/-- A static declaration needs the collection prefix from its use site. -/
def needsCollections (u : DeclarationFamily.Use) :=
  needsSelection (declarationBody u.family) (fun _ => false) false u.bindings.contains

def namedSelection (codes : Codes) (root : String) (fs : TemplateScope) (u : DeclarationFamily.Use) (site : FamilyInstance) (out : Buffer) :
    Except String Buffer := do
  let f := u.family
  let body := declarationBody f
  let writer : Writer := {
    codes, root, templates := fs, path := f.file, mask := fun _ => false, check := Collection.validate f.file, instance? := some site
    put := fun _ _ body env i s => do
      let row ← body.expandRow f.file i env.values
      return s.push (env.record f.file body.rows[i]! row)}
  let rows ← selectionRows writer body (bodyView writer body) (InstanceScope.ofUse u site) 0 (.start codes) none
  return (out.push (beginFamily site.line f) ++ rows.rows).push (dedent site.line)

def callRow (body : FamilyBody) (path : String) (env : InstanceScope) (i : Nat) (r : ExpandedRow) :
    Except String ExpandedRow := do
  let size := FamilyBody.groupEnd body.rows i - (i+1)
  let rows ← copy (fun j => body.expandRow path j env.values) (i+1) size #[]
  let tail := FamilyFragment.Invocation.following path rows.toList (Source.Rows.nesting r.text.toSubstring 0)
  return FamilyFragment.Invocation.joined r tail

def emit (codes : Codes) (path : String) (fs : TemplateScope) (head : Substring)
    (body : FamilyBody) (env : InstanceScope) (i : Nat) (out : Buffer) : Except String Buffer := do
  let row ← body.expandRow path i env.values
  if FamilyDirective.applies head then
    let row ← callRow body path env i row
    let site : FamilyInstance := ⟨body.first+i+1,out.size⟩
    let use ← (DeclarationFamily.invoke path row fs false).mapError
      (LocatedMessage.locate (fun _ => some row.origin) (some path))
    if needsCollections use then namedSelection codes path fs use site out else named use site out
  else return out.push row

def instances (codes : Codes) (path : String) (fs : TemplateScope) (mask : Nat → Bool)
    (b : StaticBlock) (parent : InstanceScope) (out : Buffer) : Except String Buffer := do
  let writer : Writer := {root:=path,templates:=fs,codes,path,mask,put := fun live => emit live path fs}
  let final ← selections writer b parent (.start codes)
  return out ++ final.rows

end FamilyOutput
end Vive.Surface.Frame
