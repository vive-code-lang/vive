-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Invocation
import Vive.Surface.Frame.Family.Prepared
import Vive.Surface.Frame.Family.Collection
import Vive.Surface.Frame.Family.Assembly

/-! Expand nested statement fragments while keeping the input's
    lexical indentation and the selected definition's sites. A
    pending row remembers the names on its own enclosing path. -/
namespace Vive.Surface.Frame.DeclarationFamily

/-- Each private scope opens at one row and ends before the next
enclosing row. All slots of a tuple share the same endpoint. -/
private def openings (s : FragmentLocals) (size : Nat) :=
  s.spans.foldl (init := Array.replicate size (0,[])) fun rows (key,spans) =>
    spans.foldl (fun plan (first,stop) => plan.modify first fun row => (stop,key :: row.2)) rows

/-- A body row inherits the innermost block that has not yet ended.
The opening row can have a different environment from its children. -/
def blockRows (plan : Array (Nat × List String)) (fixed : α)
    (enter : α → List String → α × α) : Array α :=
  (plan.foldl push ([],Array.emptyWithCapacity plan.size)).2
where
  push (state : List (Nat × α) × Array α) (site : Nat × List String) :=
    let (stack,rows) := state
    let (stop,keys) := site
    let stack := stack.dropWhile (·.1 <= rows.size)
    let outer := (stack.head?.map Prod.snd).getD fixed
    if keys.isEmpty then (stack,rows.push outer) else
      let (heading,inner) := enter outer keys
      ((stop,inner)::stack,rows.push heading)

def bindingRows (slots : Std.HashSet String) (plan : Array (Nat × List String))
    (env : Std.HashMap String α) (column : Option α → Option α := id) :=
  let fixed := env.fold (init := {}) fun (out : Std.HashMap String α) key value =>
    if slots.contains key then out else out.insert key value
  blockRows plan fixed fun outer keys =>
    -- A supplied hole keeps the name chosen on its opening row.
    let inner := keys.foldl (fun scope key =>
      let slot := env[key]? <|> if key.front == '{' then column (Family.explicit? outer (Family.unbraced key)) else none
      slot.elim scope (scope.insert key)) outer
    -- On the header the slot names the new binder. Its initializer
    -- still sees an earlier input when the bare name was inactive.
    let heading := keys.foldl (fun scope key =>
      if outer.contains key || slots.contains ("`" ++ key ++ "`") then scope else
        scope["`" ++ key ++ "`"]?.elim scope (scope.insertIfNew ("{" ++ key ++ "}"))) inner
    (heading,inner)

/-- A wrapped column can share a spelling with an independent quoted
    column. Without a bare input, keep the name in its own module and
    let the wrapped column select it only within the declared scope. -/
@[inline] def foldColumnLabels (inputs : Substitution.Bindings) (slots : Std.HashSet String)
    (init : α) (insert : α → String → α) :=
  slots.fold (init := init) fun env key =>
    if !inputs.contains key && slots.contains ("`" ++ key ++ "`") &&
        !inputs.contains ("{" ++ key ++ "}") && Identifier.valid key true then insert env key else env

def Use.columnNames (u : Use) (slots : Std.HashSet String) :=
  foldColumnLabels u.bindings slots (u.bindings,u.keys) fun env key =>
    (env.1.insert key key,env.2.insert key {declared := true})

def Use.rows (u : Use) :=
  let locals := FragmentLocals.atCall u.family u.bindings
  if locals.spans.isEmpty then (#[],#[]) else
    let slots := locals.spans.foldl (init := {}) fun (slots : Std.HashSet String) p => slots.insert p.1
    let plan := openings locals u.family.body.size
    let (names,keys) := u.columnNames slots
    -- An inferred hole declares a column. An exact syntax input would
    -- consume its braces and shadow the literal argument name too.
    let column := fun (entry : Option LocalKey) => some {entry.getD {} with declared := true}
    (bindingRows slots plan names,bindingRows slots plan keys column)

/-- The declaration and its nested expansions share the same lexical inputs. -/
@[inline] def Use.atLine (u : Use) (i : Nat) (scopes := u.rows) :=
  {u with bindings := scopes.1[i]?.getD u.bindings, keys := scopes.2[i]?.getD u.keys}

def Use.privateKeys (u : Use) :=
  let locals := u.family.locals
  let names := locals.selected?.elim locals.keys fun heads =>
    -- Only defaults that can contribute to a grammatical head need
    -- their values before the body receives its private names.
    let start := u.omitted.head?.elim 0 fun d => u.family.parameters.findIdx (·.key == d.key)
    let needed := u.omitted.take (heads.stop - start)
    FragmentLocals.select heads ({u with omitted := needed}.completed.bindings)
  names ++ u.values.map (·.formal)

def Use.scoped (u : Use) (first : Nat) (active : Active) : Use :=
  let heads? := u.family.locals.selected?.filter fun _ => active.statements
  let names := u.privateKeys
  if names.isEmpty && heads?.isNone then {u with privateRoots := .issue active.privateRoots.symbols none} else
    let stem := privateStem ++ String.intercalate "_" ((active.address first).map toString) ++ "_"
    let (bindings,keys) := Analysis.Indexed.foldlArray names (u.bindings,u.keys) fun (bindings,keys) i key =>
      let value := stem ++ toString i
      let spelling? := if active.statements then some (Family.unbraced key) else none
      let entry := {marks := [(0,{width := value.length,spelling?})],declared := active.statements : LocalKey}
      let env := bindings.insert key value
      let local_ := keys.insert key entry
      if active.statements then (env,local_) else
        -- Projection substitutes the value later, including inside names.
        let hole := selectedKey key
        if hole != key && u.bindings.contains hole then (env,local_) else
          (env.insert hole ("{" ++ value ++ "}"),local_.insert hole {marks := [(1,{width := value.length})]})
    -- Later selections share the first slot after the fixed locals.
    let selected? := heads?.map fun heads =>
      let address := privateSymbol (stem ++ toString names.size)
      -- A known column outside its lifetime keeps its original
      -- address when it opens. Only new names need delayed slots.
      -- A selected command still sees the fragment's fixed input places.
      let captured := u.values.map (·.formal)
      let select := fun args =>
        let chosen := (FragmentLocals.select heads args).filter fun key => args.contains key || !bindings.contains key
        chosen ++ captured
      {address, names := select, commands := heads.commands : CommandScope}
    let parent := active.privateRoots
    let symbols := Thunk.mk fun _ =>
      names.foldl (fun roots key => roots.insert (privateSymbol bindings[key]!)) parent.get
    {u with bindings,keys,privateRoots := .issue symbols selected?}

end Vive.Surface.Frame.DeclarationFamily

namespace Vive.Surface.Frame.FamilyFragment
open scoped Vive.Analysis.ResultOrder
open DeclarationFamily (Use)

abbrev Active := DeclarationFamily.Active

def Active.enter (active : Active) (r : ExpandedRow) (u : Use) : Active :=
  {active with parents := (u.family.definitionId,r.origin.number)::active.parents, privateRoots := u.privateRoots}

abbrev Pending := ExpandedRow × Active

def file (path : String) (r : ExpandedRow) := r.origin.file.getD path

def locate (path : String) (r : ExpandedRow) :=
  LocatedMessage.locate (fun line => if line == r.origin.number then some r.origin else none) (some path)

def indentation (r : ExpandedRow) := r.text.takeWhile Char.isWhitespace

def resolve (path : String) (fs : FamilyPass.Prepared) (row : ExpandedRow) (active : Active) :
    Except String Use := do
  let f := file path row
  let n := row.origin.number
  let use ← (DeclarationFamily.invoke path row fs.families).mapError (locate path row)
  if active.parents.any (fun caller => caller.1 == use.family.definitionId) then
    let col := row.origin.column ((indentation row).length+1)
    failAt f (Site.atPosition n col) "S_SYNTAX" s!"recursive statement fragment '{use.name}'"
  return {(use.scoped n active).completed (!active.statements) with books := fs.books}

/-- Rendering from the last row to the first puts them in source
    order at the head of the pending work. -/
def prepend (use : Use) (pad : String) :=
  rows use.rows
where
  rows (locals : Array Substitution.Bindings × Array LocalKeys) : Nat → List ExpandedRow → Except String (List ExpandedRow)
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
    let roles? := env.family.statement?.map fun name => RoleScope.statement ⟨name,none,(fun _ => none),{},true⟩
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
    let offset := name.length+1
    (base ++ ":" ++ annotation.1 ++ " := ",
     { marks := mark :: annotation.2.marks.map fun (i,m) => (offset+i,m)
       holes := annotation.2.holes.map fun (i,m) => (offset+i,m)
       modules := annotation.2.modules.map fun (i,s) => (offset+i,s)
       parameters := annotation.2.parameters.map fun (i,u) => (offset+i,u) })
  | .place => (base ++ " = ",{marks := [mark]})
  | _ => (base ++ " := ",{marks := [mark]})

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
  let p := ExpandedRow.mk pad {site.origin with fragment := some marked}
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
  u.values.toList.map (captured site env)

structure ColumnSlot where
  indent : Nat
  role : String
  name : String
  symbol : String
  literal : Bool

private def ColumnSlot.selects (s : ColumnSlot) (role value : String) :=
  let same := Family.unbraced role == s.role
  -- An inferred column shadows its protected input for this block.
  role == s.role || s.literal && same ||
    Family.unbraced value == s.name && (same || s.literal && Family.roleKey role == Family.roleKey s.role)

/-- Issue one declaration per supplied tuple field. Assembled names
    keep the original sites of their components. -/
private def tupleColumns (stem value : String) (marks : LocalMarks) (keys : LocalKeys) :
    LocalMarks × LocalKeys := Id.run do
  let .ok ts := lex "" value 1 | return (marks,keys)
  let mut rest := marks
  let mut fields := []
  let mut keys := keys
  for t in rowTemplate ts do
    let plain := t.text != "_" && Family.inputName t.text
    unless plain || t.text.contains '{' && !Family.bracedName t.text do continue
    let start := t.sourceColumn-1
    let width := t.text.length
    let (before,tail) := rest.span (·.1 < start)
    let (parts,after_) := tail.span (·.1 < start + width)
    if plain then
      unless parts.isEmpty do continue
    else
      if parts.isEmpty then continue
      let symbol := stem ++ "_" ++ toString start
      keys := keys.insert (privateSymbol symbol) {marks := parts.map fun (j,m) => (j-start,m)}
    fields := (start,{width}) :: before.reverse ++ fields
    rest := after_
  return (fields.reverse ++ rest, keys)

/-- Rename the supplied columns on the header only.
    Other operands still use the original names. -/
def tupleSlots (stem value : String) (entry : LocalKey) (parts : LocalMarks) : String × LocalKey := Id.run do
  let mut text := ""
  let mut marks := []
  let mut start := 0
  let positions := SourcePositions.build value
  for (i,m) in parts do
    text := text ++ sourceSlice value start (i-start) positions
    let name := sourceSlice value i m.width positions
    let symbol := stem ++ "_" ++ toString i
    let spelling := if name.contains '{' || name.front == '`' then name else "{" ++ name ++ "}"
    marks := (text.length, {width := symbol.length, spelling? := some spelling : LocalMark}) :: marks
    text := text ++ symbol
    start := i+m.width
  return (text ++ value.drop start, {entry with marks})

/-- Record the new slot in the same edits and private marks that carry
    operands through nested expansions. Earlier inputs keep their sites. -/
def projectRow (row : ExpandedRow) (outer inner : List ColumnSlot)
    (separator := 0) (stem := "") : ExpandedRow := Id.run do
  let some src := row.origin.fragment | return row
  if row.origin.changes.isEmpty then return row
  let positions := SourcePositions.build row.text
  let mut keys := src.keys
  let mut copy : ExpandedRow := ⟨"",row.origin.withChanges []⟩
  let mut start := 0
  for edit in row.origin.changes.reverse do
    copy := {copy with text := copy.text ++ sourceSlice row.text start (edit.start-start) positions}
    let mut value := sourceSlice row.text edit.start edit.inserted positions
    if let .bound role entry 0 := row.origin.token (edit.start+1) then
      let roles := if edit.start+1 < separator then inner else outer
      if edit.start+1 < separator && value.front == '(' then
        let prefix_ := stem ++ "T" ++ Identifier.component (Family.roleKey role)
        let arg := entry.getD {}
        let ordered := arg.marks.mergeSort (fun a b => a.1 < b.1)
        let columns := tupleColumns prefix_ value ordered keys
        let (tuple,slots) := tupleSlots prefix_ value arg columns.1
        value := tuple
        keys := columns.2.insert role slots
      else if let some s := roles.find? (·.selects role value) then
        let wrap := value.front == '{' || role.front == '{'
        value := if wrap then "{" ++ s.symbol ++ "}" else s.symbol
        let source := if s.name.startsWith privateStem && entry.any (!·.marks.isEmpty) then
            "{" ++ s.name ++ "}"
          else s.name
        let mark := {width := s.symbol.length, spelling? := if s.literal then none else some source : LocalMark}
        -- Keep the input's component sites under a key the source cannot
        -- write. The new private mark identifies the whole column.
        keys := if edit.start+1 < separator && !s.literal && s.name.contains '{' && !Family.bracedName s.name then
            keys.insert (privateSymbol s.symbol) (entry.getD {})
          else keys
        keys := keys.insert role {entry.getD {} with marks := [(wrap.toNat,mark)]}
    copy := copy.replace edit.removed value
    start := edit.start + edit.inserted
  return {text := copy.text ++ row.text.drop start, origin := {copy.origin with fragment := some {src with keys}}}

/-- Consume each complete marked interpolation once. Unfilled and
    literal components keep their spelling for the identifier reader. -/
def columnName (t : Token) (marks : LocalMarks) (select : String → String) :=
  let ordered := marks.mergeSort (fun a b => a.1 < b.1)
  let holes := ordered.map fun (i,m) => (i-1,{m with width := m.width+2})
  (RowBinding.compose t holes id fun _ _ text =>
    (if Family.inBraces text then select (Family.unbraced text) else text, false)).text

/-- The spelling of a whole supplied column can depend on a selection
    that has not run yet. Only marked components can defer that name. -/
private def loopInput (path : String) (sites : Array RowOrigin) (ts : Array Token) :=
  match FamilyDirective.loopInput path ts with
  | .ok r => Except.ok r
  | .error _ => FamilyDirective.loopInput path (ts.map fun (t : Token) => Id.run do
    unless t.text.contains '{' && !Family.bracedName t.text do return t
    let some row := sites[t.sourceLine-1]? | return t
    let .bound _ (some arg) offset := row.token t.sourceColumn | return t
    let marks := if offset == 0 then arg.marks else (arg.slice offset t.text.length).marks
    unless Identifier.valid (columnName t marks (fun _ => "X")) true do return t
    return {t with text := Identifier.privatePrefix ++ t.text})

/-- A projected catalog reads source after the fragment calls expand.
    Assign each supplied binder before a helper receives the same text
    as an unrelated operand. The selector still sees the outer scope. -/
def projectInputs (u : Use) (rows : List ExpandedRow) (active : Active) : List ExpandedRow := Id.run do
  unless rows.any (fun r => FamilyDirective.control? r.text.toSubstring.trimLeft == some "for") do return rows
  let src := rows.toArray
  let lines := src.map (·.text)
  let sites := src.map (·.origin)
  let privateKeys := u.privateKeys
  let stem := privateStem ++ "P_" ++ String.intercalate "_" ((active.address 0).map toString) ++ "_"
  let mut scope : List ColumnSlot := []
  let mut out := Array.emptyWithCapacity src.size
  let mut depth := 0
  for i in [:src.size] do
    if i < out.size then continue
    let row := src[i]!
    let margin := FamilyBody.padding row.text
    if depth == 0 && FamilyBody.content row.text then
      scope := scope.dropWhile (·.indent >= margin)
      if FamilyDirective.control? row.text.toSubstring.trimLeft == some "for" then
        let .ok (ts,stop) := StaticBlock.header u.family.file lines i | out := out.push row; continue
        let .ok (b,c) := loopInput u.family.file sites (rowTemplate ts) | out := out.push row; continue
        let sep := c.tokens[c.pos-1]!
        let mut inner := scope
        for (name,key) in RowBinding.inputSlots sites c.tokens 0 b.names c.tokens do
          -- An input can also supply the whole tuple, including its punctuation.
          unless b.names.contains name do continue
          let literal := privateKeys.contains key
          if name == "_" then continue
          let name := if privateName name then name.drop Identifier.privatePrefix.length else name
          -- The header and its selector can read different roles at the
          -- same source key. Both occurrences share a mark and its width.
          let brace := if key.front == '{' then "H" else "N"
          let quote := if (Family.unbraced key).front == '`' then "Q" else "S"
          let symbol := stem ++ brace ++ quote ++ Identifier.component (Family.roleKey key)
          inner := ⟨margin,key,name,symbol,literal⟩ :: inner
        for j in [i:stop] do
          let r := src[j]!
          let split := if j+1 < sep.line then r.text.length+1 else if j+1 == sep.line then sep.column else 0
          out := out.push (projectRow r scope inner split stem)
        scope := inner
        continue
    depth := Source.Rows.nesting row.text.toSubstring depth
    out := out.push (if scope.isEmpty then row else projectRow row scope scope)
  return out.toList

def issuedRows (active : Active) (rows : List ExpandedRow) :=
  let scope := GroupBoundary.fragment active.root active.parents
  rows.map fun r => {r with origin := {r.origin with boundary := scope}}

def inserted (u : Use) (site : ExpandedRow) (active : Active) (tail : List Pending) :
    Except String (List Pending) := do
  let pad := indentation site
  let rows ← if u.family.assembly then FamilyAssembly.render u pad else prepend u pad u.family.body.size []
  let rows := if active.statements then issuedRows active rows else projectInputs u rows active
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
    if h : i < n then arrange path n tail (out.push ⟨⟨i,h⟩,if note then 0 else d⟩)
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

/-- Code members and literal table cells can spell fragment keywords. -/
def tableMask (p : FamilyPass.Prepared) := Source.Rows.literalRows p.rows ExpandedRow.text

def hidden (p : FamilyPass.Prepared) : Std.HashSet Nat := .ofList (tableMask p)

namespace Body

def read (path : String) (p : FamilyPass.Prepared) (statements := true) : Except String (Batch × Blocks) :=
  if p.rows.any invokes then
    let mask := hidden p
    let rows := (Invocation.grouped path p.rows.toList mask.contains).mapIdx fun i r => (r, ({root := i+1,statements} : Active))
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

/-- Choose a decimal component beyond the suffixes of the literal names. -/
def unusedSuffix (literals : List String) : String :=
  let n := literals.foldl (fun k s => max k ((s.splitOn "_").getLast!.toNat?.getD 0 + 1)) 0
  "_" ++ toString n

/-- Projection reads the rows as source. Give the marked identifiers a
    common fresh suffix if a literal uses their prefix. Recording just
    the insertions preserves the authored columns of every operand. -/
private def projected (rows : Array ExpandedRow) : Array ExpandedRow := Id.run do
  let mut literals := []
  let mut edits := #[]
  for i in [:rows.size] do
    let r := rows[i]!
    unless r.text.contains privateStem.front do continue
    let mut positions := #[]
    let .ok ts := lex "" r.text 1 | continue
    for t in ts do
      let literal := Source.labelName t.text
      unless literal.startsWith privateStem do continue
      if let some m := r.origin.privateMark? t.column t.text then
        positions := positions.push (t.column - 1 + m.width)
        -- An input used only as a binder may have no unmarked occurrence.
        if let some name := m.spelling? then
          let label := Family.unbraced name
          if label.startsWith privateStem then literals := label :: literals
      else literals := literal :: literals
    if !positions.isEmpty then edits := edits.push (i,positions)
  if literals.isEmpty then return rows
  let suffix := unusedSuffix literals
  let mut out := rows
  for (i,positions) in edits do
    let src := rows[i]!
    let mut row := {src with text := ""}
    let mut start := 0
    for stop in positions do
      row := {row with text := row.text ++ sourceSlice src.text start (stop-start)}
      row := row.replace 0 suffix
      start := stop
    out := out.set! i {row with text := row.text ++ src.text.drop start}
  return out

def finish (path : String) (p : FamilyPass.Prepared) (statements := true) : Except String (Option Expansion) := do
  let (out,tree) ← Body.read path p statements
  if !out.expanded then return none
  let order ← Body.place path out.rows tree
  let rows := Body.render out.rows order
  return some (Expansion.pack (if statements then rows else projected rows))

end Vive.Surface.Frame.FamilyFragment
