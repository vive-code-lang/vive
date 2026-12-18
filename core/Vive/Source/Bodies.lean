-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.Variants
import Vive.Source.NumericTables
import Vive.Source.Bodies.Dispatch
import Vive.Source.Rows.Physical
import Vive.Source.Blocks
import Vive.Source.Headers.Nominal
import Vive.Source.FileNames
import Vive.Source.FrameInterface
import Vive.Surface.Export.Sharing
import Vive.Surface.Frame.CodeColumns
import Vive.Surface.Frame.Logical
import Vive.Surface.Frame.Statements

/-! Read physical procedures and lower indented logical bodies using
    the declarations prepared by the header pass. -/
namespace Vive.Source
namespace Bodies

structure Context extends lexical : FrameInterface where
  file : Option String
  headers : Headers
  procedures : Procedures := {}
  interfaces : Interfaces
  /-- The original interface for declarations outside templates. -/
  raw : FrameInterface
  sites : Array Surface.Frame.RowOrigin := #[]

def Context.path (ctx : Context) := ctx.file.getD "<source>"

/-- Only initial declarations contribute lexical places to a physical worker. -/
private def localRows (d : Declaration) : List (List String) := Id.run do
  let mut rows := []
  for ln in d.body do
    match ln.words with
    | "locals" :: names => rows := names :: rows
    | "tabulate" :: _ => continue
    | _ => break
  return rows.reverse

private abbrev SlotTypes := Surface.Frame.RecordShapes × Std.HashMap String (Option String)

private def Context.slotTypes (ctx : Context) (p : Procedure) (rows : List (List String)) : SlotTypes := Id.run do
  let (calls,shapes) := ctx.calls.enter p.name ctx.shapes
  let formals := p.frame.formals ++ p.frame.entry.flatMap fun f => match f with
    | .group marker => calls.framePlaces ctx.path marker
    | _ => []
  let mut types := p.frame.withTypes fun typeOf =>
    Std.HashMap.ofList (formals.map fun f => (f.name,typeOf f))
  for names in rows do
    for decl in sharedTypes names do
      if let [name,ty] := splitFields decl ':' then
        types := types.insert (if name.endsWith "?" then name.dropRight 1 else name) (some ty)
  return (shapes,types)

private def SlotTypes.hasPlace (slots : SlotTypes) (word : String) : Bool := Id.run do
  let (shapes,types) := slots
  if types.contains word then return true
  let path := word.splitOn "."
  let (root,tail) := Core.FieldProjection.receiver types.contains (path.headD word) path.tail
  let some ty := types[root]?.join | return false
  return ((shapes.withSlotType ty).project ty tail).isOk

private def Context.hasPlace (ctx : Context) (p : Procedure) (rows : List (List String)) : String → Bool :=
  (ctx.slotTypes p rows).hasPlace

private abbrev SlotIndex := {f // f = Context.hasPlace}

private def sameRows : List (List String) → List (List String) → Bool
  | x :: xs,y :: ys => withPtrEq x y (fun _ => x == y) (by rintro rfl; exact beq_self_eq_true _) && sameRows xs ys
  | [],[] => true
  | _,_ => false

private theorem sameRows_eq (xs ys : List (List String)) : sameRows xs ys = true ↔ xs = ys := by
  induction xs generalizing ys <;> cases ys <;> simp_all [sameRows,withPtrEq]

/-- Prepare the slot table lazily. After the local rows the reader shares
    the same header and words. The lookup is exact even for other frames. -/
private def prepare (ctx : Context) (p : Procedure) (rows : List (List String)) : SlotIndex :=
  let idx := Core.deferredIndex fun _ => ctx.slotTypes p rows
  let find := fun c q rs name =>
    let known := idx.get.hasPlace name
    if sameRows rows rs &&
        withPtrEq ctx c (fun _ => known == c.hasPlace p rows name) (by rintro rfl; exact beq_self_eq_true _) &&
        withPtrEq p q (fun _ => c.hasPlace p rows name == c.hasPlace q rows name) (by rintro rfl; exact beq_self_eq_true _) then
      known else c.hasPlace q rs name
  ⟨find, by
    funext c q rs name
    simp only [find,Bool.and_eq_true,withPtrEq,sameRows_eq,beq_iff_eq]
    split
    · rename_i h
      rw [←h.1.1]
      exact h.1.2.trans h.2
    · rfl⟩

structure State where
  helpers : Surface.GeneratedHelpers := {}
  blocks : Blocks.State
  slots : SlotIndex := ⟨_,rfl⟩

private def State.indexAt (s : State) (ctx : Context) : SlotIndex := Id.run do
  if ctx.sites.isEmpty then return s.slots
  let some d := s.blocks.current | return s.slots
  let some p := d.procedure | return s.slots
  if d.body.isEmpty || d.body.back?.any (fun ln => ln.words.head? == some "locals") then
    return prepare ctx p (localRows d)
  return s.slots

theorem State.indexAt_eq (s : State) (ctx : Context) : s.indexAt ctx = s.slots :=
  Subtype.ext ((s.indexAt ctx).property.trans s.slots.property.symm)

def State.append (s : State) (group : Array Declaration) : State :=
  {s with blocks.result.declarations := s.blocks.result.declarations ++ group}

def State.appendFrame (s : State) (group : Array Declaration) : State :=
  let (helpers,group) := s.helpers.collect group
  {s.append group with helpers}

abbrev Step := Except String (State × Rows.Extent)

/-- Module origins also occur on raw instructions. Only private names
    need the lexical rewriting done when lowering a logical body. -/
def needsFrame (site : Surface.Frame.RowOrigin) : Bool :=
  site.fragment.any fun row => row.keys.fold (fun found _ k => found || !k.marks.isEmpty) false

/-- Unstructured operands have no lexical identity for a fragment local. -/
def Context.requirePlain (ctx : Context) (first stop : Nat) : Except String Unit :=
  if live : first ≤ stop ∧ first-1 < ctx.sites.size then
    let site := ctx.sites[first-1]'live.2
    if needsFrame site then
      Surface.failAt ctx.path (.atPosition first 1) "S_SYNTAX"
        "use a fragment with private locals inside fn"
    else ctx.requirePlain (first+1) stop
  else .ok ()
termination_by stop+1-first

/-- Only the clause prefix is grammar. Architecture names, operands
    and literal instruction text belong to the selected declaration. -/
def Context.assemblyPrefix (ctx : Context) (row : Rows.Row) (words : List String) : Except String Unit :=
  Rows.foldWords row words (row.slice.contains '\n') () fun _ _ n col word =>
    Rows.Physical.requireWord ctx.sites ctx.path n col word

def Context.instructions (ctx : Context) (row : Rows.Row) (s : State) (d : Declaration) : Step := do
  ctx.assemblyPrefix row ["instructions"]
  let indent := AssemblyText.width row.slice
  let roles ← match AssemblyText.prepare row.slice with
    | .error e => Surface.failAt ctx.path (.atPosition row.number (indent+1)) "S_SYNTAX" e
    | .ok roles => pure roles
  let start := roles.start ctx.file row.number d.body
  let (stop,body) := AssemblyText.read roles row.slice.str indent ctx.file row.after start
  if let some r := instructionSelector? row then
    Surface.failAt ctx.path (.atPosition r.number (AssemblyText.width r.slice+1))
      "S_SYNTAX" "put instruction selections in an asm fragment or an assembly declaration"
  if body.size == start.size then
    Surface.failAt ctx.path (.atPosition row.number (indent+1)) "S_SYNTAX" "expected an indented assembly instruction"
  return ({s with blocks.current := some {d with body}},row.after.extent stop)

private def lexicalWorker (calls : Surface.Frame.Callables) (line : Line) (t : Surface.Token)
    (qualifier := "") : Except String String := do
  match calls.targetAt qualifier t with
  | .ok (worker,_) =>
    -- The header bound explicit arguments at their own sites.
    let n := Targets.name t.text
    return if n == t.text then worker else Targets.withName t.text n (Targets.name worker)
  | .error why => line.problem why

def Context.headerWorker (ctx : Context) (row : Rows.Row) (d : Declaration)
    (tokens : Array Surface.Token := #[]) (qualifier := "") : Except String Declaration := do
  if ctx.sites.isEmpty && qualifier.isEmpty then return d
  let words := d.header.words
  let some site := headerTarget? words | return d
  let some name := words[site.position]? | return d
  let calls := ctx.calls
  let first ← match tokens[0]? with
    | some t => pure t
    | none => do
      let raw := lineTokens row.slice
      let some written := headerTarget? raw | return d
      let parts := Headers.wordTokens row raw
      if let some start := written.disposer? then
        for i in [start:written.position] do
          let t := parts[i]!
          Rows.Physical.requireWord ctx.sites ctx.path t.line t.column t.text
      pure parts[written.position]!
  if site.native then return d
  let worker := Targets.name name
  let name ← if worker == name then pure name else do
    let some route := calls.typeName? | pure name
    let route := Headers.withParameters route row (words[words.idxOf "proc"+1]?.getD "")
    if tokens.isEmpty then
      let ty ← Headers.memberType route ctx.path (name.drop worker.length) first.line (first.column+worker.length)
      pure (worker ++ ty)
    else
      Surface.SyntaxResult.inFile ctx.path <|
        Surface.Frame.boundWord {path := ctx.path,tokens,typeName? := some route} tokens.size name true
  let target ← lexicalWorker calls d.header {first with text := name} qualifier
  return {d with header := {d.header with content := .text (words.set site.position target)}}

def Context.logical (ctx : Context) (row : Rows.Row) (state : State) (header : Surface.Frame.Logical.Header) : Step := do
  if header.instructions then
    ctx.requirePlain row.number (row.number+header.trailing)
    return ({state with blocks.current := some header.declaration},row.headerSkip header.trailing)
  if header.declaration.words.head? == some "extern" then
    let d ← ctx.headerWorker row header.declaration header.callbackTokens header.qualifier
    let ds ← Surface.Frame.Interface.elaborate ctx.raw.calls d
    return (state.append ds,row.headerSkip header.trailing)
  let last := row.through header.trailing
  let (body,stop) := Rows.indented last header.bodyRange?
  let group ← Surface.Frame.Logical.lower ctx.path ctx.file header body (last.number + 1)
    ctx.lexical ctx.sites
  return (state.appendFrame group,row.after.extent stop)

def Context.elaborate (ctx : Context) (row : Rows.Row) (state : State) (d : Declaration) : Except String State := do
  let ds ← if d.words.head? == some "codes" then
      -- parseCore remaps the generated rows and their diagnostics together.
      Surface.Frame.CodeColumns.elaborate (ctx.raw.codes.columnScope d) d id
    else if d.words.head? == some "table" then NumericTables.read row d
    else
      let d ← ctx.headerWorker row d
      let calls := if d.words matches "impl" :: _ | ["record",_,"dynamic",_] then
        ctx.calls else ctx.raw.calls
      Surface.Frame.elaborateDeclaration calls ctx.shapes d
  return state.append ds

/-- Only typed operands use the nominal namespace. In particular, the
    target of a generic call and its type arguments bind separately. -/
private def bindType (route : Surface.TypeLookup) (path op : String) (target : Bool)
    (i : Nat) (t : Surface.Token) : Except String Surface.Token := do
  let w := t.text
  if !target && hasMarker w '%' then
    let key ← Surface.Frame.Logical.issuedFrame route path (.atPosition t.line (t.column+1)) (w.drop 1)
    return {t with text := "%" ++ key}
  if op == "field" && i == 3 then
    let some (owner,field) := Identifier.qualified w | return t
    let name ← Headers.memberType route path owner t.line t.column
    return {t with text := name ++ "." ++ field}
  let layout := LayoutQuery.typeOperand op i
  let offset :=
    if op == "locals" then (w.takeWhile (· != ':')).length + 1
    else if layout then 0
    else if target then (Targets.name w).length
    else w.length
  if offset >= w.length then return t
  let ty ← Headers.memberType route path (w.drop offset) t.line (t.column+offset)
  return {t with text := w.take offset ++ ty}

/-- The base and each coordinate of a window can have different suppliers. -/
private def Context.requirePlace (ctx : Context) (bound : String → Bool)
    (word : String) (line column : Nat) : Except String Unit := do
  let read := fun (part : String) pos => do
    if part.front.isDigit then return
    let site := Surface.Site.atPosition line pos
    if let some root := ctx.calls.freeInput? (site.token part) then
      let (slot,_) := Core.FieldProjection.receiver bound root (part.splitOn ".").tail
      if hasMarker part '%' || bound slot || (slot != part && bound part) then
        Surface.failAt ctx.path site "S_NAME" s!"fragment needs an input for '{root}'. Pass a syntax argument to expand."
  let some (base,coords) := Surface.Frame.windowParts? word | read word column
  let mut pos := column
  for part in base :: coords do
    read part pos
    pos := pos + part.length + 1

private def Context.label (ctx : Context) (t : Surface.Token) : Except String Unit := do
  if (ctx.calls.fragment? t.toSite).isSome then
    Surface.failAt ctx.path t.toSite "S_NAME" s!"pass the caller label '{t.text}' as a syntax input"

private def Context.typedOperands (ctx : Context) (idx : SlotIndex) (row : Rows.Row) (current : Option Declaration)
    (line : Line) : Except String Line := do
  if current.any (·.words.head? == some "asm") then
    unless line.words.head? == some "|" do
      ctx.assemblyPrefix row (line.words.take (if line.words.head? == some "operand" then 2 else 1))
    return line
  let calls := ctx.calls
  if current.isNone && line.words.head? != some "bind" then
    let header := (ctx.procedures[row.number]?.map Prod.fst).getD line
    return (← ctx.headerWorker row {header}).header
  if current.any (·.procedure.isNone) then return line
  let (label,body) := statement line.words
  let op := body.headD ""
  let args := body.tail
  -- A variant return injects its payload before returning success.
  let variantReturn := op == "return" && (args matches _ :: _ :: _)
  let op := if variantReturn then "inject" else op
  let targets := Targets.indices (op :: args)
  let typed := op == "locals" || op == "field" || (LayoutQuery.fromOp? op).isSome || !targets.isEmpty
  let origin := ctx.sites[row.number-1]?
  let fragment := origin.any (·.statement?.isSome)
  -- Dedenting supplies no tokens. A continuation can supply one on a later line.
  let continued := row.slice.contains '\n'
  let expanded := fragment || origin.any fun r =>
    continued || r.changes.any fun edit => edit.start != 0 || edit.inserted != 0
  let rewrite := typed || Surface.Frame.Callables.byteAccess op || args.any Core.ByteFields.isExtent
  unless expanded || rewrite do return line
  let roles := if expanded then Rows.Physical.fragmentOperand op args targets else fun _ => some .selector
  let slot := fun w => current.any fun d => d.procedure.any fun p => idx.val ctx p (localRows d) w
  let name := ((current.bind (·.procedure)).map (·.name)).getD ""
  let route := if typed then calls.localTypes? name else none
  let head := if label.isSome then 2 else 1
  let (_,words) ← Rows.foldWords row line.words continued
      (targets,#[]) fun (targets,words) n l col word => do
    let site := Surface.Site.atPosition l col
    let t := site.token word
    if n < head then
      if n == 0 && label.isSome then
        if expanded then
          Rows.Physical.requireWord ctx.sites ctx.path l (col + word.length - 1) ":"
          ctx.label (site.token (word.dropRight 1))
      else if expanded then Rows.Physical.readPart .opcode ctx.sites ctx.path l col word
      return (targets,words)
    let i := n+1-head
    let (target,later) := Targets.consume targets i
    let role := if target then some .selector else roles i
    if expanded then Rows.Physical.readPart (Rows.Physical.actual op word role) ctx.sites ctx.path l col word
    if role == some .label then ctx.label t
    let extent := Core.ByteFields.isExtent word && !(calls.placeVisible t && slot word)
    if fragment && role == some .place && !extent then
      let place := if op == "match" then Core.Syntax.Variants.matchSlot word else word
      ctx.requirePlace slot place l col
    unless rewrite do return (later,words)
    let t ← route.elim (pure t) (bindType · ctx.path op target i t)
    if !target && extent && operandRole (op :: args) i == .place then
      if let some size ← calls.extentAt t (!calls.placeVisible t) then
        return (later,words.push {t with text := toString size})
    let text ← if target then lexicalWorker calls line t else pure t.text
    return (later,words.push {t with text})
  unless rewrite do return line
  let args ← calls.fieldArgs op words.toList
  return {line with content := .text (line.words.take head ++ args.words)}

/-- The ordinary reader uses the original words. Check any pending
    counts before a physical annotation loses the site of its operand. -/
def Context.issuedOperands (ctx : Context) (idx : SlotIndex) (row : Rows.Row) (s : Blocks.State)
    (line : Line) : Except String Blocks.State := do
  if ctx.sites.isEmpty then
    unless ctx.calls.nominals.counts.isEmpty do
      discard (ctx.typedOperands idx row s.current line)
    s.add ctx.calls.nominals line
  else
    let ln ← ctx.typedOperands idx row s.current line
    let capture := if s.current.isSome then none else ctx.procedures[row.number]?.map Prod.snd
    s.add ctx.calls.nominals ln capture

def Context.bindOperands (ctx : Context) :=
  ctx.issuedOperands ⟨_,rfl⟩

theorem Context.issuedOperands_eq (ctx : Context) (idx : SlotIndex) : ctx.issuedOperands idx = ctx.bindOperands := by
  rw [show idx = ⟨_,rfl⟩ from Subtype.ext idx.property]
  rfl

def Context.step (ctx : Context) (row : Rows.Row) (state : State) : Step := do
  let read (view : Rows.Row) (last : Nat) (skip : Rows.Extent) : Step := do
    ctx.requirePlain row.number last
    let idx := state.indexAt ctx
    let blocks ← state.blocks.read ctx.calls.nominals ctx.file view (ctx.issuedOperands idx view)
    return ({state with blocks, slots := idx},skip)
  match directive ctx.headers ctx.interfaces row state.blocks.current with
  | some .fileGroup =>
    if ctx.sites[row.number-1]?.any (fun site => !site.changes.isEmpty) then
      Surface.failAt ctx.path (Surface.Site.atPosition row.number 1) "S_SYNTAX"
        "file imports must be written outside templates"
    let (imports,extent) ← FileImport.readRow ctx.path row
    let group := imports.map fun d => ({header := ⟨d.line,d.words,ctx.file,1⟩} : Declaration)
    return (state.append group,extent)
  | some .moduleHeader =>
    let (_,extent) ← FileImport.moduleRow ctx.path row
    return (state,extent)
  | some .continued =>
    let (view,stop) ← Rows.openRow ctx.path row
    read view stop.number (row.after.extent stop)
  | none => read row row.number {}
  | some (.instructions decl) => ctx.instructions row state decl
  | some .metadata => return (state,{})
  | some (.interface stop ds) => return (← ds.foldlM (ctx.elaborate row) state, row.after.extent stop)
  | some (.logical header) => ctx.logical row state header

def Context.read (ctx : Context) (source : String) : Except String Module := do
  let initial : State := {blocks := {result := {file := ctx.file}}}
  (← Rows.foldM source ctx.step {} initial).blocks.finished

end Bodies
end Vive.Source
