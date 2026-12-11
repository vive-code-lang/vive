-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Direct
import Vive.Surface.Frame.Family.Collection
import Vive.Surface.Frame.Family.Assembly

/-! Expand nested statement fragments while keeping the input's
    lexical indentation and the selected definition's sites. A
    pending row remembers the names on its own enclosing path. -/
namespace Vive.Surface.Frame.FamilyFragment
open scoped Vive.Analysis.ResultOrder
open DeclarationFamily (Use)

abbrev Active := DeclarationFamily.Active

def Active.permit (active : Active) (r : ExpandedRow) :=
  if !active.veto.isEmpty && active.veto.contains (active.address r.origin.number) then none
  else active.site?.bind (· r)

def Active.enter (active : Active) (r : ExpandedRow) (u : Use) : Active :=
  let site? := (active.permit r).bind (Direct.nested u)
  {active with parents := (u.name,r.origin.number)::active.parents, site?,privateRoots := u.privateRoots}

abbrev Pending := ExpandedRow × Active

def invokes (row : ExpandedRow) := FamilyDirective.invokes row.text.toSubstring

/-- Declaration expansion can change physical line numbers. In
    that case the next pass masks the emitted text and uses each
    row's origin for error reporting. -/
def commentMask (p : FamilyPass.Prepared) :=
  if p.expanded then Source.Comments.hidden (Expansion.pack p.rows).source else p.hidden

def candidate (r : ExpandedRow) := (Direct.head? r.text.toSubstring).isSome

def calls (r : ExpandedRow) (active : Active) := invokes r || ((active.permit r).isSome && candidate r)

def file (path : String) (r : ExpandedRow) := r.origin.file.getD path

def locate (path : String) (r : ExpandedRow) :=
  LocatedMessage.locate (fun line => if line == r.origin.number then some r.origin else none) (some (file path r))

def indentation (r : ExpandedRow) := r.text.take (r.text.length-r.text.trimLeft.length)

def resolve (path : String) (fs : FamilyPass.Prepared) (row : ExpandedRow) (active : Active) :
    Except String Use := do
  let f := file path row
  let n := row.origin.number
  let use ← (DeclarationFamily.invoke f row fs.families).mapError (locate path row)
  if active.parents.any (fun caller => caller.1 == use.name) then
    let col := row.origin.column ((indentation row).length+1)
    failAt f (Site.atPosition n col) "S_SYNTAX" s!"recursive statement fragment '{use.name}'"
  return {(use.scoped n active).completed with books := fs.books}

/-- Rendering from the last row to the first puts them in source
    order at the head of the pending work. -/
def prepend (use : Use) (pad : String) (active : Active) : Nat → List Pending → Except String (List Pending)
  | 0, stack => .ok stack
  | k+1, stack => do
    let row ← use.family.expandRow k use.bindings pad use.keys use.privateRoots
    prepend use pad active k ((row,active)::stack)

/-- A type parameter is textual. Captures and private places may shadow
    a type's spelling without changing the type of an initializer. -/
structure Inputs where
  bindings : Substitution.Bindings
  textual : Thunk (Std.HashSet String)

def bindingHead (name : String) (env : Inputs) (v : DeclarationFamily.Capture) : String :=
  match v.type? with
  | none => name ++ " := "
  | some ty =>
    let arg := env.bindings.getD ty.val ty.val
    let typeName := if arg != ty.val && env.textual.get.contains ty.val then arg else ty.val
    "let " ++ name ++ ":" ++ typeName ++ " = "

/-- Replace the invocation prefix with a private binding. The expression
    keeps its caller column and any marks from an enclosing expansion. -/
def captured (site : ExpandedRow) (env : Inputs) (v : DeclarationFamily.Capture) : ExpandedRow :=
  let name := env.bindings.getD v.formal ""
  let before := site.text.take v.start
  let pad := indentation {site with text := before}
  let removed := before.length - pad.length
  let scope := site.origin.fragment.getD ⟨site.text,{}⟩
  let key := (scope.source.drop (site.origin.column (pad.length+1)-1)).take removed
  let keys := match v.supplied? with
    | none => scope.keys
    | some (_,roles) => scope.keys.insert ".." {marks:=roles}
  let start := if v.type?.isSome then "let ".length else 0
  let marked := {scope with keys := keys.insert key {marks:=[(start,{width:=name.length})]}}
  let p := ExpandedRow.mk pad {site.origin with fragment := some marked}
  let row := p.replace removed (bindingHead name env v)
  let expr := (site.text.drop v.start).take (v.stop-v.start)
  let row := match v.supplied? with
    | none => {row with text := row.text ++ expr}
    | some (text,_) => row.replace expr.length text
  row.replace (site.text.length-before.length-expr.length) ""

def initializers (u : Use) (site : ExpandedRow) :=
  let textual : Thunk (Std.HashSet String) := Thunk.mk fun _ =>
    u.family.parameters.foldl (fun ns f => if f.input.captured then ns else ns.insert f.key) {}
  u.values.toList.map (captured site ⟨u.bindings,textual⟩)

def inserted (u : Use) (site : ExpandedRow) (active : Active) (tail : List Pending) :
    Except String (List Pending) := do
  let rows ← if u.family.assembly then do
      let rs ← FamilyAssembly.render u (indentation site)
      pure (rs.map (·,active) ++ tail)
    else prepend u (indentation site) active u.family.body.size tail
  return (initializers u site).map (·,active) ++ rows

def drain (path : String) (fs : FamilyPass.Prepared) (stack : List Pending) (rows : Array ExpandedRow) :
    Except String (Array ExpandedRow) := do
  match stack with
  | [] => return rows
  | (row,active)::tail =>
    if calls row active then
      let use ← resolve path fs row active
      let pending ← inserted use row (active.enter row use) tail
      drain path fs pending rows
    else drain path fs tail (rows.push row)
partial_fixpoint

structure Batch where
  expanded : Bool
  rows : Array ExpandedRow

namespace Body

/-- A position in the ordinary expansion. No substitution touches a
    supplied block. Only its leading indentation is translated. -/
structure Placement (n : Nat) where
  index : Fin n
  shift : Int

def align (r : ExpandedRow) (width : Nat) : ExpandedRow :=
  let old := FamilyBody.padding r.text
  if width == old then r else
    let edit : Replacement := ⟨0,old,width⟩
    ⟨String.mk (List.replicate width ' ') ++ r.text.trimLeft,
     {r.origin with changes := edit :: r.origin.changes}⟩

def Placement.read (rs : Array ExpandedRow) (p : Placement rs.size) :=
  let r := rs[p.index]
  if p.shift == 0 then r else align r (FamilyBody.padding r.text + p.shift).toNat

/-- A fragment can end with another open fragment. Keep the lexical
    request in the stream until its surrounding block is in place. -/
inductive Piece where
  | line (site : ExpandedRow) (index : Nat) (trivia : Bool)
  | call (site : ExpandedRow) (before : List Piece)
      (after_ : Option (Nat × List Piece))

def Piece.row : Piece → ExpandedRow
  | .line site .. | .call site .. => site

def Piece.content : Piece → Bool
  | .line _ _ note => !note
  | .call .. => true

abbrev Blocks := Option (Array Piece)

def hole (u : Use) := u.family.body.findIdx? Collection.bodyMarker

/-- All leaves preceding the first splice are already in final order.
    Inner calls can begin the plan on behalf of their outer calls. -/
def start (items : Blocks) (marker : Option Nat) (rows : Array ExpandedRow) : Blocks :=
  if items.isNone && marker.isSome then some (rows.mapIdx fun i r => .line r i true)
  else items

/-- An instruction selection can move or omit the authored splice. -/
def insertion (site : ExpandedRow) (u : Use) (marker : Option Nat) (children : Array Piece) : Option (Nat × Nat) := do
  let at_ ← marker
  if u.family.assembly then
    let number := u.family.firstLine + at_
    let i ← children.findIdx? fun p => p.row.origin.file == some u.family.file && p.row.origin.number == number
    return (i, FamilyBody.padding (← children[i]?).row.text)
  return (at_ + u.values.size, FamilyBody.padding site.text + (FamilyBody.padding u.family.body[at_]! - u.family.indent))

def branch (site : ExpandedRow) (u : Use) (marker : Option Nat) (children : Array Piece) : Piece :=
  match insertion site u marker children with
  | none => .call site children.toList none
  | some (i,col) =>
    .call site (children.extract 0 i).toList (some (col,(children.extract (i+1) children.size).toList))

def close (site : ExpandedRow) (u : Use) (marker : Option Nat) (before children : Blocks) : Blocks :=
  match before,children with
  | some items,some nested => some (items.push (branch site u marker nested))
  | _,_ => children

def line (r : ExpandedRow) (index : Nat) (masked : Bool) (source : Option Source.Rows.Row) : Piece :=
  let text := (source.map (·.slice)).getD r.text.toSubstring
  .line r index (masked || !FamilyBody.content r.text || (Lexer.noteRows? text).isSome)

/-- Record block boundaries while resolving each invocation once. The
    active path belongs to the provider of each individual row. -/
def collect (path : String) (fs : FamilyPass.Prepared) (stack : List Pending)
    (ignore : Nat → Bool) (notes : Array Source.Rows.Row) (at_ : Nat)
    (out : Batch) (items : Blocks) : Except String (Batch × Blocks) := do
  match stack with
  | [] => return (out,items)
  | (r,active)::rest =>
    let masked := ignore at_
    if !masked && calls r active then
      let u ← resolve path fs r active
      let kids ← inserted u r (active.enter r u) []
      let marker := hole u
      let before := start items marker out.rows
      let (next,children) ← collect path fs kids (fun _ => false) #[] 0 {out with expanded := true} (before.map fun _ => #[])
      collect path fs rest ignore notes (at_+1) next (close r u marker before children)
    else
      let rows := out.rows.push r
      let next := items.map fun xs => xs.push (line r (rows.size-1) masked notes[at_-1]?)
      collect path fs rest ignore notes (at_+1) {out with rows} next
partial_fixpoint

abbrev Item := Piece × Int

def depth (x : Item) : Int := FamilyBody.padding x.1.row.text + x.2

def attached (level : Int) (item : Item) := !item.1.content || depth item > level

def failure (path : String) (site : ExpandedRow) (reason : String) : Except String α :=
  failAt (file path site) (.atPosition site.origin.number
    (site.origin.column (FamilyBody.padding site.text + 1))) "S_SYNTAX" reason

def nest (xs : List Piece) (delta : Int) : List Item := xs.map (·,delta)

/-- Resolve outer splices before nested calls see their input. -/
def arrange (path : String) (n : Nat) (stack : List Item)
    (out : Array (Placement n)) : Except String (Array (Placement n)) := do
  match stack with
  | [] => return out
  | (.line _ i note,d)::tail =>
    if h : i < n then arrange path n tail (out.push ⟨⟨i,h⟩,if note then 0 else d⟩)
    else throw "invalid statement fragment position"
  | (.call _ kids none,d)::tail => arrange path n (nest kids d ++ tail) out
  | (.call site pre (some (col,post)),d)::tail =>
    if let some repeated := post.find? (fun p => Collection.bodyMarker p.row.text) then
      failure path repeated.row "a fragment can select ..body only once"
    let level := FamilyBody.padding site.text + d
    let (body,rest) := tail.span (attached level)
    let some first := body.find? (·.1.content)
      | failure path site "expected an indented fragment body"
    let start := depth first
    if let some bad := body.find? (fun x => x.1.content && depth x < start) then
      failure path bad.1.row "inconsistent fragment body indentation"
    let shift := col + d - start
    let middle := body.map fun (piece,k) => (piece,k+shift)
    arrange path n (nest pre d ++ middle ++ nest post d ++ rest) out
partial_fixpoint

end Body

structure Inspection where
  active : Active
  tokens : Array Token
  column : Nat
  masked : Bool

abbrev Reader := ExpandedRow × Inspection

/-- Preserve tokens across placement, including code before or after a
    multiline comment. Only the first token's column shifts with its row. -/
def intervals (rows : Array Pending) (ts : Array Token) (offset := 0)
    (mask : Std.HashSet Nat := {}) : List Reader := Id.run do
  let mut stream := #[]
  let mut cursor := 0
  for h : i in [:rows.size] do
    let line := offset+i
    let (r,a) := rows[i]
    let stop := Logical.Calls.through (ts.size-1) (fun j => ts[j]!.line == line) cursor
    let words := ts.extract cursor stop
    let view : Inspection := ⟨a,words,words[0]?.map (·.column) |>.getD 0,mask.contains line⟩
    stream := stream.push (r,view)
    cursor := stop
  return stream.toList

def providerRows (kids : List Pending) : List Reader :=
  let source := String.intercalate "\n" (kids.map (·.1.text))
  intervals kids.toArray ((lexFrame "" source 0).toOption.getD #[])

/-- Select names against the same block placement as the final renderer.
    Only the unexpanded rows attached to a marker need translation. -/
def placed (site : ExpandedRow) (u : Use) (kids rest : List Reader) : Except String (List Reader) := do
  let some marker := Body.hole u | return kids ++ rest
  let level := FamilyBody.padding site.text
  let (body,tail) := rest.span fun (r,view) => Body.attached level (Body.line r 0 view.masked none,0)
  let all := (kids ++ body).toArray
  let rows := all.map Prod.fst
  let pieces := all.mapIdx fun i (r,view) => Body.line r i view.masked none
  let n := kids.length
  let branch := Body.branch site u marker (pieces.extract 0 n)
  let tree := branch :: (pieces.extract n pieces.size).toList
  let order ← Body.arrange "" rows.size (Body.nest tree 0) #[]
  let placed := order.toList.map fun p =>
    let view := (all[p.index.val]'(by simpa [rows] using p.index.isLt)).2
    (p.read rows,{view with column := (view.column + p.shift).toNat})
  return placed ++ tail

abbrev Veto := Std.HashSet (List Nat)

/-- Track only ordinary calls whose active lexical binding overrides a
    tentative fragment selection. The expansion path distinguishes repeated
    uses of a single provider row. -/
def overrides (fs : FamilyPass.Prepared) (stack : List Reader) (scope : Direct.Scope)
    (veto : Veto) : Except String Veto := do
  match stack with
  | [] => return veto
  | (r,view)::rest =>
    let active := view.active
    if view.tokens.isEmpty then overrides fs rest scope veto
    else
      let next := scope.row view.column view.tokens
      if !view.masked && calls r active then
        if !invokes r && (scope.depth > 0 || (Direct.head? r.text.toSubstring).any next.shadows) then
          overrides fs rest next (veto.insert (active.address r.origin.number))
        else
          let .ok u := resolve "" fs r active | return veto
          let .ok kids := inserted u r (active.enter r u) [] | return veto
          let .ok rows := placed r u (providerRows kids) rest | return veto
          overrides fs rows scope veto
      else overrides fs rest next veto
partial_fixpoint

abbrev Entries := Std.HashMap Nat Active

/-- Code members and literal table cells can spell fragment keywords. -/
def tableMask (p : FamilyPass.Prepared) (comments : Std.HashSet Nat) : List Nat := Id.run do
  let mut inside := false
  let mut rows := Source.Catalog.literalRows p.rows ExpandedRow.text comments
  for h : i in [:p.rows.size] do
    if comments.contains (i+1) then continue
    let r := p.rows[i]
    if Source.staticTable r.text.toSubstring then inside := true
    else if inside && Source.Rows.topLevel r.text.toSubstring then inside := false
    else if inside && invokes r then rows := (i+1)::rows
  return rows

def hidden (p : FamilyPass.Prepared) :=
  let comments := commentMask p
  comments.insertMany (tableMask p comments)

def entriesIn (p : FamilyPass.Prepared) (mask : Std.HashSet Nat) (offset : Nat)
    (rows : Array ExpandedRow) (ts : Array Token) (sites : Direct.Sites) (out : Entries) : Entries := Id.run do
  let start := fun i => ({root := i, site? := sites[i]?.map (fun rule => fun _ => some rule)} : Active)
  let stream := intervals (rows.mapIdx (fun i r => (r,start (i+offset)))) ts offset mask
  let veto := (overrides p stream {} {}).toOption.getD {}
  let mut out := out
  for (i,_) in sites do out := out.insert i {start i with veto}
  return out

def entries (p : FamilyPass.Prepared) : Entries :=
  p.families.published.rule?.elim {} fun rule =>
    let mask := hidden p
    Direct.regions p rule mask {} (entriesIn p mask)

def startAt (sites : Entries) (i : Nat) : Active := sites[i]?.getD {root := i}

def activeAt (p : FamilyPass.Prepared) (i : Nat) := startAt (entries p) i

def interested (p : FamilyPass.Prepared) := !(entries p).isEmpty || p.rows.any invokes

def visit (path : String) (fs : FamilyPass.Prepared) (i : Nat) (masked : Bool) (row : ExpandedRow) (out : Batch) :
    Except String Batch := do
  if !masked && calls row (activeAt fs i) then return ⟨true,← drain path fs [(row,activeAt fs i)] out.rows⟩
  else return {out with rows:=out.rows.push row}

def walk (path : String) (fs : FamilyPass.Prepared) (src : Array ExpandedRow) (mask : Std.HashSet Nat)
    (pos : Nat) (out : Batch) : Except String Batch := do
  if live : pos < src.size then
    let next ← visit path fs (pos+1) (mask.contains (pos+1)) src[pos] out
    walk path fs src mask (pos+1) next
  else return out
termination_by src.size-pos

def execute (path : String) (p : FamilyPass.Prepared) : Except String Batch :=
  if interested p then walk path p p.rows (hidden p) 0 ⟨p.expanded,#[]⟩
  else pure ⟨p.expanded,p.rows⟩

namespace Body

def notes (p : FamilyPass.Prepared) (mask : Std.HashSet Nat) :=
  if mask.isEmpty then #[] else Source.Rows.all (Expansion.pack p.rows).source

def read (path : String) (p : FamilyPass.Prepared) : Except String (Batch × Blocks) :=
  let sites := entries p
  if !sites.isEmpty || p.rows.any invokes then
    let mask := hidden p
    let rows := p.rows.mapIdx fun i r => (r, startAt sites (i+1))
    collect path p rows.toList mask.contains (notes p mask) 1 ⟨p.expanded,#[]⟩ none
  else .ok (⟨p.expanded,p.rows⟩,none)

def place (path : String) (rs : Array ExpandedRow) (tree : Blocks) :
    Except String (Option (Array (Placement rs.size))) := do
  let some items := tree | return none
  return some (← arrange path rs.size (nest items.toList 0) #[])

def render (rs : Array ExpandedRow) (order : Option (Array (Placement rs.size))) : Array ExpandedRow :=
  match order with
  | none => rs
  | some items => items.map (Placement.read rs)

end Body

def finish (path : String) (p : FamilyPass.Prepared) : Except String (Option Expansion) := do
  let (out,tree) ← Body.read path p
  if !out.expanded then return none
  let order ← Body.place path out.rows tree
  return some (Expansion.pack (Body.render out.rows order))

end Vive.Surface.Frame.FamilyFragment
