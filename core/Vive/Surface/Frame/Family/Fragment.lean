-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Invocation
import Vive.Surface.Frame.Family.Prepared
import Vive.Surface.Frame.Family.Collection
import Vive.Surface.Frame.Family.Assembly

/-! Expand nested statement fragments while keeping the input's
    lexical indentation and the selected definition's sites. A
    pending row remembers the names on its own enclosing path. -/
namespace Vive.Surface.Frame.DeclarationFamily

/-- A body row inherits the innermost block that has not yet ended. -/
def blockRows (plan : Array (Nat × List String)) (fixed : α)
    (enter : α → List String → α) : Array α :=
  (plan.foldl push ([],Array.emptyWithCapacity plan.size)).2
where
  push (state : List (Nat × α) × Array α) (site : Nat × List String) :=
    let (stack,rows) := state
    let (stop,keys) := site
    let stack := stack.dropWhile (·.1 <= rows.size)
    let outer := (stack.head?.map Prod.snd).getD fixed
    if keys.isEmpty then (stack,rows.push outer) else
      let inner := enter outer keys
      ((stop,inner)::stack,rows.push inner)

abbrev RowBindings := Substitution.Bindings × LocalKeys

/-- A slot's value and lexical origin enter and leave the same scope. -/
def bindingRows (scopes : FragmentScopes) (env : RowBindings) : Array RowBindings :=
  let fixed := scopes.names.foldl (fun (bs,ks) key => (bs.erase key,ks.erase key)) env
  blockRows scopes.openings fixed fun outer names =>
    names.foldl (fun (bs,ks) key =>
      ((env.1[key]?).elim bs (bs.insert key), (env.2[key]?).elim ks (ks.insert key))) outer

def Use.rows (u : Use) :=
  u.family.locals.scopes?.elim #[] (bindingRows · (u.bindings,u.keys))

/-- The declaration and its nested expansions share the same lexical inputs. -/
@[inline] def Use.atLine (u : Use) (i : Nat) (scopes := u.rows) :=
  let row := scopes[i]?.getD (u.bindings,u.keys)
  {u with bindings := row.1, keys := row.2}

def Use.privateKeys (u : Use) := u.family.locals.keys ++ u.values.map (·.formal)

def Use.scoped (u : Use) (first : Nat) (active : Active) : Use :=
  let names := u.privateKeys
  if names.isEmpty then {u with privateRoots := active.privateRoots} else
    let stem := privateStem ++ String.intercalate "_" ((active.address first).map toString) ++ "_"
    let (bindings,keys) := Analysis.Indexed.foldlArray names (u.bindings,u.keys) fun (bindings,keys) i key =>
      let value := stem ++ toString i
      let spelling? := some key
      let entry : LocalKey :=
        {marks := [(0,{width := value.length,spelling?})],declared := true,generatedPrefix := u.family.locals.prefixes.contains key}
      (bindings.insert key value,keys.insert key entry)
    let parent := active.privateRoots
    let symbols := Thunk.mk fun _ =>
      names.foldl (fun roots key => roots.insert (privateSymbol bindings[key]!)) parent.get
    {u with bindings,keys,privateRoots := symbols}

end Vive.Surface.Frame.DeclarationFamily

namespace Vive.Surface.Frame.FamilyFragment
open scoped Vive.Analysis.ResultOrder
open DeclarationFamily (Use)

abbrev Active := DeclarationFamily.Active

def Active.enter (active : Active) (r : ExpandedRow) (u : Use) : Active :=
  {active with parents := (u.family.definitionId,r.origin.number) :: active.parents, privateRoots := u.privateRoots}

abbrev Pending := ExpandedRow × Active

def file (path : String) (r : ExpandedRow) := r.origin.file.getD path

def locate (path : String) (r : ExpandedRow) :=
  LocatedMessage.locate (fun line => if line == r.origin.number then some r.origin else none) (some path)

def indentation (r : ExpandedRow) := r.text.takeWhile Char.isWhitespace

def resolve (path : String) (fs : FamilyPass.Prepared) (row : ExpandedRow) (active : Active) : Except String Use := do
  let f := file path row
  let n := row.origin.number
  let use ← (DeclarationFamily.invoke path row fs.families).mapError (locate path row)
  if use.family.assembly && !active.assembly then
    let col := row.origin.column ((indentation row).length+1)
    failAt f (Site.atPosition n col) "S_SYNTAX" "expand an asm fragment inside an assembly declaration"
  if active.parents.any (fun caller => caller.1 == use.family.definitionId) then
    let col := row.origin.column ((indentation row).length+1)
    failAt f (Site.atPosition n col) "S_SYNTAX" s!"recursive statement fragment '{use.name}'"
  let issued := use.scoped n active
  let ready := if DeclarationFamily.immediate use.family then issued else issued.completed
  let u := {ready with books := fs.books}
  u.resolveInputs fs.families fs.books path n (source := f)

/-- Rendering from the last row to the first puts them in source
    order at the head of the pending work. -/
def prepend (use : Use) (pad : String) :=
  rows use.rows
where
  rows (locals : Array DeclarationFamily.RowBindings) : Nat → List ExpandedRow → Except String (List ExpandedRow)
    | 0, stack => .ok stack
    | k+1, stack => do
      let call := use.atLine k locals
      let row ← use.family.expandRow k call.bindings pad call.keys use.privateRoots
      rows locals k (row::stack)

/-- Syntax parameters and static counts can occur inside an annotation.
    Runtime inputs and locals cannot shadow a type's spelling. -/
structure Inputs where
  bindings : Substitution.Bindings
  parameters : Thunk (Std.HashMap String TemplateInput)
  types : Thunk Substitution.Bindings
  family : DeclarationFamily
  keys : LocalKeys

def introducer : TemplateBinding → String
  | .place => "place "
  | .constant => "static "
  | .value _ => ""

def Inputs.annotation (env : Inputs) (ty : String) : String × LocalKey :=
  if (env.parameters.get[ty]?).any (fun input => !input.captured) then
    (env.bindings.getD ty ty,env.keys.getD ty {})
  else if Identifier.valid ty then
    let roles? := env.family.statement?.map fun name => RoleScope.statement ⟨name,(fun _ => none),{},true⟩
    (ty,{modules := [(0,{file := env.family.file,roles?})]})
  else DeclarationFamily.markedText ty env.types.get env.keys env.family .annotation

def bindingHead (name : String) (env : Inputs) (v : DeclarationFamily.Capture) : String × LocalKey :=
  let name := Family.unbraced name
  let first := introducer v.binding
  let mark : Nat × LocalMark := (first.length,{width := name.length})
  let base := first ++ name
  match v.binding with
  | .value (some ty) =>
    let annotation := env.annotation ty.val
    let offset := base.length+1
    let typed := base ++ ":" ++ annotation.1
    (typed ++ " := ",
     { syntaxOffsets := (base.length,true) :: (typed.length+1,true) ::
         annotation.2.syntaxOffsets.map fun (i,b) => (offset+i,b)
       marks := mark :: annotation.2.marks.map fun (i,m) => (offset+i,m)
       holes := annotation.2.holes.map fun (i,m) => (offset+i,m)
       modules := annotation.2.modules.map fun (i,s) => (offset+i,s)
       parameters := annotation.2.parameters.map fun (i,u) => (offset+i,u) })
  | .place => (base ++ " = ",{marks := [mark],declared := true})
  | _ => (base ++ " := ",{marks := [mark],declared := true})

/-- Replace the invocation prefix with a private binding. The expression
    keeps its caller column and any marks from an enclosing expansion. -/
def captured (site : ExpandedRow) (env : Inputs) (v : DeclarationFamily.Capture) : ExpandedRow :=
  let name := env.bindings.getD v.formal ""
  let before := site.text.take v.start
  let pad := indentation {site with text := before}
  let removed := before.length - pad.length
  let scope := site.origin.atCall.fragment.getD {source:=site.text,keys:={}}
  let expr := sourceSlice site.text v.start (v.stop-v.start)
  let original := fun start width =>
    sourceSlice scope.source (site.origin.column (start+1)-1) width scope.positions
  let key := original pad.length removed
  let keys := match v.supplied? with
    | none => scope.keys
    | some (_,roles) =>
      -- Earlier edits can move the forwarding marker into a joined row.
      let marker := if site.origin.changes.isEmpty || expr.isEmpty then expr else original v.start expr.length
      scope.keys.insert marker roles
  let head := bindingHead name env v
  let marked := {scope with keys := keys.insert key head.2}
  let p := ExpandedRow.mk pad {site.origin with
    fragment := some marked,
    -- Omitted operands have an empty span. A forwarded input spans the marker.
    defaultInput := v.start == v.stop}
  let row := p.replace removed head.1
  let row := match v.supplied? with
    | none => {row with text := row.text ++ expr}
    | some (text,_) => row.replace expr.length text
  row.replace (site.text.length-before.length-expr.length) ""

def captureInputs (u : Use) : Inputs :=
  let params : Thunk (Std.HashMap String TemplateInput) := Thunk.mk fun _ =>
    u.family.parameters.foldl (fun ns f =>
      if f.input matches .text | .capture .constant then ns.insert f.key f.input else ns) {}
  let types := Thunk.mk fun _ =>
    let names := params.get
    let erase := u.bindings.keys.filter (!names.contains ·)
    erase.foldl (·.erase ·) u.bindings
  ⟨u.bindings,params,types,u.family,u.keys⟩

def initializers (u : Use) (site : ExpandedRow) :=
  let env := captureInputs u
  let site := {site with origin := {site.origin with privateRoots := u.privateRoots}}
  u.values.toList.map (captured site env)

def issuedRows (active : Active) (rows : List ExpandedRow) :=
  let scope := GroupBoundary.fragment active.root active.parents
  rows.map fun r => {r with origin := {r.origin with boundary := scope}}

def inserted (u : Use) (site : ExpandedRow) (active : Active) (tail : List Pending) :
    Except String (List Pending) := do
  let pad := indentation site
  let rows ← if u.family.assembly then FamilyAssembly.render u pad else prepend u pad u.family.body.size []
  let rows := issuedRows active rows
  let body := Invocation.grouped u.family.file rows (fun _ => false)
  return (initializers u site ++ body).map (·,active) ++ tail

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
     r.origin.withChanges (edit :: r.origin.changes)⟩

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

/-- An indented caller also needs a placement decision when no splice was selected. -/
def supplied (site : ExpandedRow) : List Pending → Bool
  | [] => false
  | (r,_) :: rest => if FamilyBody.content r.text then FamilyBody.padding r.text > FamilyBody.padding site.text
    else supplied site rest

def start (items : Blocks) (needed : Bool) (rows : Array ExpandedRow) : Blocks :=
  if items.isNone && needed then some (rows.mapIdx fun i r => .line r i true)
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

def line (r : ExpandedRow) (index : Nat) (masked : Bool) : Piece :=
  .line r index (masked || !FamilyBody.content r.text)

/-- Record block boundaries while resolving each invocation once. The
    active path belongs to the provider of each individual row. -/
def collect (path : String) (fs : FamilyPass.Prepared) (stack : List Pending)
    (ignore : Nat → Bool) (at_ : Nat)
    (out : Batch) (items : Blocks) : Except String (Batch × Blocks) := do
  match stack with
  | [] => return (out,items)
  | (r,active)::rest =>
    let masked := ignore at_
    if !masked && invokes r then
      let u ← resolve path fs r active
      let kids ← inserted u r (active.enter r u) []
      let marker := hole u
      let before := start items (marker.isSome || supplied r rest) out.rows
      let (next,children) ← collect path fs kids (fun _ => false) 0 {out with expanded := true} (before.map fun _ => #[])
      collect path fs rest ignore (at_+1) next (close r u marker before children)
    else
      let rows := out.rows.push r
      let next := items.map fun xs => xs.push (line r (rows.size-1) masked)
      collect path fs rest ignore (at_+1) {out with rows} next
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
    if h : i < n then
      let place := (⟨⟨i,h⟩,if note then 0 else d⟩ : Placement n)
      arrange path n tail (out.push place)
    else throw "invalid statement fragment position"
  | (.call site kids none,d)::tail =>
    if (tail.find? (·.1.content)).any (attached (FamilyBody.padding site.text + d)) then
      failure path site "this fragment selected no ..body for the supplied block"
    else arrange path n (nest kids d ++ tail) out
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

namespace Body

def read (path : String) (p : FamilyPass.Prepared) : Except String (Batch × Blocks) :=
  if p.rows.any invokes then
    let sites := Source.Rows.fragmentSites p.rows ExpandedRow.text
    let mask := sites.mask
    let rows := (Invocation.grouped path p.rows.toList mask.contains).mapIdx fun i r =>
      (r, ({root := i+1,assembly := sites.assembly.contains (i+1)} : Active))
    collect path p rows mask.contains 1 ⟨p.expanded,#[]⟩ none
  else .ok (⟨p.expanded,p.rows⟩,none)

def closes (r : ExpandedRow) := r.origin.boundary.closes

def continues (r : ExpandedRow) :=
  r.text.isEmpty || r.text.front.isWhitespace || Source.codeEnd r.text.toSubstring

/-- A family can finish with a header whose body follows the
    instantiation. Avoid building an order for ordinary declarations. -/
def followed (rs : Array ExpandedRow) : Bool := Id.run do
  let mut closing := false
  for r in rs do
    if closing then
      if r.text.isEmpty then continue
      if continues r then return true
    closing := closes r
  return false

/-- Keep the generated scope ends after the supplied body. All
    authored rows retain their order, shifts and original locations. -/
def closeAfterBody (rs : Array ExpandedRow) (order : Array (Placement rs.size)) :=
  let (rows,ends) := order.foldl next (#[],#[])
  rows ++ ends
where
  next (s : Array (Placement rs.size) × Array (Placement rs.size)) (p : Placement rs.size) :=
    let (rows,ends) := s
    let r := rs[p.index]
    if closes r then (rows,ends.push p)
    else if continues r then (rows.push p,ends)
    else ((rows ++ ends).push p,#[])

def place (path : String) (rs : Array ExpandedRow) (tree : Blocks) :
    Except String (Option (Array (Placement rs.size))) := do
  let some items := tree | do
    unless followed rs do return none
    return some (closeAfterBody rs (Array.ofFn fun i => ⟨i,0⟩))
  let order ← arrange path rs.size (nest items.toList 0) #[]
  return some (if followed rs then closeAfterBody rs order else order)

def render (rs : Array ExpandedRow) (order : Option (Array (Placement rs.size))) : Array ExpandedRow :=
  match order with
  | none => rs
  | some items => items.map (Placement.read rs)

end Body

def finish (path : String) (p : FamilyPass.Prepared) : Except String (Option Expansion) := do
  let (out,tree) ← Body.read path p
  if !out.expanded then return none
  let order ← Body.place path out.rows tree
  let rows := Body.render out.rows order
  return some (Expansion.pack rows)

end Vive.Surface.Frame.FamilyFragment
