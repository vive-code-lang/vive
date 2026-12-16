-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.Variants
import Vive.Source.NumericTables
import Vive.Source.Bodies.Dispatch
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

private def SlotTypes.bound : SlotTypes → String → Bool
  | (shapes,types),word =>
    if types.contains word then true else
    let path := word.splitOn "."
    let (root,tail) := Core.FieldProjection.receiver types.contains (path.headD word) path.tail
    types[root]?.join.any fun ty => ((shapes.withSlotType ty).project ty tail).isOk

private def Context.extentPlace (ctx : Context) (p : Procedure) (rows : List (List String)) : String → Bool :=
  (ctx.slotTypes p rows).bound

private abbrev ExtentIndex := {f // f = Context.extentPlace}

private def sameRows : List (List String) → List (List String) → Bool
  | x :: xs,y :: ys => withPtrEq x y (fun _ => x == y) (by rintro rfl; exact beq_self_eq_true _) && sameRows xs ys
  | [],[] => true
  | _,_ => false

private theorem sameRows_eq (xs ys : List (List String)) : sameRows xs ys = true ↔ xs = ys := by
  induction xs generalizing ys <;> cases ys <;> simp_all [sameRows,withPtrEq]

/-- Prepare the slot table lazily. After the local rows the reader shares
    the same header and words. The lookup is exact even for other frames. -/
private def prepare (ctx : Context) (p : Procedure) (rows : List (List String)) : ExtentIndex :=
  let idx := Core.deferredIndex fun _ => ctx.slotTypes p rows
  let find := fun c q rs name =>
    let known := idx.get.bound name
    if sameRows rows rs &&
        withPtrEq ctx c (fun _ => known == c.extentPlace p rows name) (by rintro rfl; exact beq_self_eq_true _) &&
        withPtrEq p q (fun _ => c.extentPlace p rows name == c.extentPlace q rows name) (by rintro rfl; exact beq_self_eq_true _) then
      known else c.extentPlace q rs name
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
  extents : ExtentIndex := ⟨_,rfl⟩

private def State.indexAt (s : State) (ctx : Context) : ExtentIndex := Id.run do
  if ctx.sites.isEmpty then return s.extents
  let some d := s.blocks.current | return s.extents
  let some p := d.procedure | return s.extents
  if d.body.isEmpty || d.body.back?.any (fun ln => ln.words.head? == some "locals") then
    return prepare ctx p (localRows d)
  return s.extents

theorem State.indexAt_eq (s : State) (ctx : Context) : s.indexAt ctx = s.extents :=
  Subtype.ext ((s.indexAt ctx).property.trans s.extents.property.symm)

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

def Context.instructions (ctx : Context) (row : Rows.Row) (s : State) (d : Declaration) : Step := do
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
  d.mapCallback fun name => do
    let calls := ctx.calls
    let first ← match tokens[0]? with
      | some t => pure t
      | none => do
        let words := lineTokens row.slice
        let some i := workerOperand? words | return name
        pure (Headers.wordTokens row words)[i]!
    let worker := Targets.name name
    let name ← if worker == name then pure name else do
      let some route := calls.typeName? | pure name
      let words := d.header.words
      let route := Headers.withParameters route row (words[words.idxOf "proc"+1]?.getD "")
      if tokens.isEmpty then
        let ty ← Headers.memberType route ctx.path (name.drop worker.length) first.line (first.column+worker.length)
        pure (worker ++ ty)
      else
        Surface.SyntaxResult.inFile ctx.path <|
          Surface.Frame.boundWord {path := ctx.path,tokens,typeName? := some route} tokens.size name true
    lexicalWorker calls d.header {first with text := name} qualifier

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
  let offset :=
    if op == "locals" then (w.takeWhile (· != ':')).length + 1
    else if i == 2 && (LayoutQuery.fromOp? op).isSome then 0
    else if target then (Targets.name w).length
    else w.length
  if offset >= w.length then return t
  let ty ← Headers.memberType route path (w.drop offset) t.line (t.column+offset)
  return {t with text := w.take offset ++ ty}

/-- The base and each coordinate of a window can have different suppliers. -/
private def Context.requireInput (ctx : Context) (bound : String → Bool) (word : String)
    (line column : Nat) : Except String Unit := do
  let check := fun (part : String) pos => do
    if part.front.isDigit then return
    let site := Surface.Site.atPosition line pos
    let some root := ctx.calls.freeInput? (site.token part) | return
    let (slot,_) := Core.FieldProjection.receiver bound root (part.splitOn ".").tail
    if hasMarker part '%' || bound slot || (slot != part && bound part) then
      Surface.failAt ctx.path site "S_NAME" s!"fragment needs an input for '{root}'. Pass a syntax argument to expand."
  let some (base,coords) := Surface.Frame.windowParts? word | check word column
  let mut pos := column
  for part in base :: coords do
    check part pos
    pos := pos + part.length + 1

/-- Control rows delimit actuals differently. In a fork or dispatch,
    `else` can name a slot. In a direct call it can name the target. -/
private def fragmentPlaces (op : String) (args : List String) (targets : List Nat) : Nat → Bool :=
  match op with
  | "locals" | "return" | "jump" | "branch" => fun _ => false
  | "match" | "case" => fun _ => true
  | "dispatch" | "taildispatch" =>
    let start := targets.getLast?.getD 0 + 1
    let stop := args.idxOf "->"
    fun i => i == 1 || (start < i && i ≤ stop)
  | "fork" | "parallel" =>
    let stop := args.idxOf "->"
    fun i => i ≤ stop
  | _ =>
    let start := if op == "inject" then 2 else targets.getLast?.getD 0
    let stop := start + ((args.drop start).takeWhile Call.argument).length
    fun i => i ≤ stop

private def Context.typedOperands (ctx : Context) (idx : ExtentIndex) (row : Rows.Row) (current : Option Declaration)
    (line : Line) : Except String Line := do
  let calls := ctx.calls
  if current.isNone && line.words.head? != some "bind" then
    let header := (ctx.procedures[row.number]?.map Prod.fst).getD line
    return (← ctx.headerWorker row {header}).header
  if current.any (·.procedure.isNone) then return line
  let (label,op :: args) := statement line.words | return line
  -- A variant return injects its payload before returning success.
  let op := if op == "return" && (args matches _ :: _ :: _) then "inject" else op
  let targets := Targets.indices (op :: args)
  let typed := op == "locals" || op == "field" || (LayoutQuery.fromOp? op).isSome || !targets.isEmpty
  let fragment := ctx.sites[row.number-1]?.any (·.statement?.isSome)
  let rewrite := typed || Surface.Frame.Callables.byteAccess op || args.any Core.ByteFields.isExtent
  unless fragment || rewrite do return line
  let places := if fragment then fragmentPlaces op args targets else fun _ => false
  let bound := fun w => current.any fun d => d.procedure.any fun p => idx.val ctx p (localRows d) w
  let name := ((current.bind (·.procedure)).map (·.name)).getD ""
  let route := if typed then calls.localTypes? name else none
  let head := if label.isSome then 2 else 1
  let (_,words) ← Rows.foldWords row line.words (row.slice.contains '\n')
      (targets,#[]) fun (targets,words) n l col word => do
    if n < head then return (targets,words)
    let i := n+1-head
    let (target,later) := Targets.consume targets i
    if places i && !target && !Core.ByteFields.isExtent word && operandRole (op :: args) i == .place then
      let place := if op == "match" then Core.Syntax.Variants.matchSlot word else word
      ctx.requireInput bound place l col
    unless rewrite do return (later,words)
    let t := (Surface.Site.atPosition l col).token word
    let t ← route.elim (pure t) (bindType · ctx.path op target i t)
    let text ←
      if target then lexicalWorker calls line t
      else if !Core.ByteFields.isExtent t.text || operandRole (op :: args) i != .place then pure t.text
      -- Deferring a literal even when both files select the same layout
      -- would expose the caller's unrelated places.
      else if !calls.placeVisible t then calls.extentAt t true
      else
        let issued := calls.extentAt t
        if issued.toOption != some t.text && bound t.text then pure t.text else issued
    return (later,words.push {t with text})
  unless rewrite do return line
  let args ← calls.fieldArgs op words.toList
  return {line with content := .text (line.words.take head ++ args)}

/-- The ordinary reader uses the original words. Check any pending
    counts before a physical annotation loses the site of its operand. -/
def Context.issuedOperands (ctx : Context) (idx : ExtentIndex) (row : Rows.Row) (current : Option Declaration)
    (line : Line) : Except String Line :=
  if !ctx.sites.isEmpty then ctx.typedOperands idx row current line
  else if ctx.calls.nominals.counts.isEmpty then .ok line
  else (ctx.typedOperands idx row current line).map fun _ => line

def Context.bindOperands (ctx : Context) :=
  ctx.issuedOperands ⟨_,rfl⟩

theorem Context.issuedOperands_eq (ctx : Context) (idx : ExtentIndex) : ctx.issuedOperands idx = ctx.bindOperands := by
  rw [show idx = ⟨_,rfl⟩ from Subtype.ext idx.property]
  rfl

def Context.headerScope (ctx : Context) (r : Rows.Row) (current : Option Declaration) :=
  if ctx.sites.isEmpty || current.isSome then none else ctx.procedures[r.number]?.map Prod.snd

def Context.step (ctx : Context) (row : Rows.Row) (state : State) : Step := do
  let read (view : Rows.Row) (last : Nat) (skip : Rows.Extent) : Step := do
    ctx.requirePlain row.number last
    let idx := state.indexAt ctx
    let blocks ← state.blocks.read ctx.calls.nominals ctx.file view
      (ctx.issuedOperands idx view state.blocks.current) (ctx.headerScope view state.blocks.current)
    return ({state with blocks, extents := idx},skip)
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
