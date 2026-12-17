-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Analysis.Reachable.Fold
import Vive.Surface.Driver.CallJson
import Vive.Surface.Driver.TemplateDeclarations
import Vive.Surface.Frame.CodeNames.Data
import Vive.Surface.Frame.Family.Named
import Vive.Surface.Frame.Family.Render
import Vive.Surface.Frame.Family.StaticWord

namespace Vive.Surface.Driver
open Lean TemplateDeclarations

private def roleFacts (r : Frame.PlaceTypes) (spell : String → String) : Json :=
  let spell := fun ty => displayType (spell ty) ""
  let named := r.named.toList.map fun (name,ty) =>
    let row := Json.mkObj <| [("type",toJson (spell ty)),("edit",toJson (r.editInputs.contains name))] ++
      Json.opt "local" (r.forBody.named[name]?.map spell)
    (name,reportOpening row r.inputOpenings[name]?)
  Json.mkObj <| Json.opt "default" (r.defaultType.map spell) ++ [("named",Json.mkObj named)]

private def reportRoles (row : Json) (types : List String) (spell : String → String)
    (roles? : Option Frame.PlaceTypes) :=
  match roles? with
  | none => (row,types)
  | some r => (row.setObjVal! "roles" (roleFacts r spell),r.defaultType.toList ++ r.named.values ++ types)

/-- Let ordinary header substitution select whole signatures and input
    splices. Each selected name stands for a group marker during review. -/
private def headerGroups (path : String) (ts : Array Token) (issuer : Frame.IssuedSignatures) : Array Token := Id.run do
  let .ok h := Frame.Logical.prepareHeader path ts | return #[]
  let .ok (header,_) := Frame.Logical.substitute path h.tokens {} {issuer? := some issuer} "" | return #[]
  let mut names := #[]
  for i in [:header.size] do
    if header[i]!.text == "<captured>" then names := names.push header[i+1]!
  return names

private abbrev Keys := Frame.Substitution.Bindings
private abbrev Origin := String × Nat
private abbrev MemberName := Origin × String
private abbrev MemberPath := List (String × Option MemberName)

/-- A fragment operand can also fill a hole or the beginning of a
    longer name. Keep those spellings with the supplying row. -/
private structure Spelling where
  whole? : Option MemberName := none
  late : List (Option String × MemberName) := []
  /-- A caller column can still supply a label or part of a name. -/
  component := false
  /-- Passing the supplied cell through a helper preserves its spelling. -/
  exact := false
  /-- An unbound quote stays lexical inside a name until a helper rebinds it. -/
  lexical := false
  openPart := false
  caller := false
  deriving BEq, Hashable

private structure RoleSource where
  literal : MemberName
  chosen : MemberName
  alias : Bool
  deriving BEq, Hashable

private structure Binding where
  site : Origin
  text : String
  refs? : Option (List (String × String)) := none
  /-- A nested invocation fixed this name, even in a composed selector. -/
  literal := false
  /-- The name of this column comes from a syntax input. -/
  suppliedColumn := false
  /-- A known interpolation whose complete name belongs to the instantiation. -/
  emitted := false
  /-- A member or name component spelled before the statement row. -/
  spelling? : Option Spelling := none
  /-- The supplying argument fixes the role read by a helper. -/
  workerRole? : Option RoleSource := none
  /-- Catalogs supplied by an earlier declaration when this operand was passed. -/
  siblings : List String := []
  deriving BEq, Hashable

/-- A heading's syntax inputs bind at the supplying call or default.
    Interpolated names can also select cells at the call. -/
private structure SuppliedHeading where
  site : Origin
  text : String
  earlier : List (String × Option Binding)
  cells : List (String × Option Binding) := []
  defaultKey? : Option String := none
  deriving BEq, Hashable

private def SuppliedHeading.defaulted (h : SuppliedHeading) := h.defaultKey?.isSome

private structure Fixed extends Binding where
  /-- A static value selected by the argument binder on this row. -/
  issuedWord := false
  /-- Keep the static selection through a leading syntax input and an imported name. -/
  tests : List (String × Int) := []
  /-- An open static value selects names in its receiving scope. -/
  openWord := false
  /-- An indexed use keeps the whole selector even if its bare spelling
      resolves to a scalar member of the same catalog. -/
  column? : Option MemberName := none
  /-- This spelling reaches a private column in the supplying fragment. -/
  privateColumn? : Option String := none
  /-- A sequence supplied by a lexical place hides the table at this name. -/
  place? : Option String := none
  /-- A whole local heading binds in the issuing scope, before later defaults. -/
  worker? : Option SuppliedHeading := none
  deriving BEq, Hashable

private abbrev Captured := Std.HashMap String (Option Fixed)
private structure Projection where
  origin : Origin
  fields : List (List String)
  inputs : List (String × Option Fixed)
  siblings : List String := []
  deriving BEq, Hashable

private abbrev Constants := List (String × Json)
/-- The public parameter that supplies an operand may already require a
    place or a compile-time value. Forwarding preserves that requirement. -/
private inductive Supply where
  | fixed | caller | place | constant
  deriving BEq, Hashable, Inhabited

private def publicSupply : Frame.TemplateInput → Supply
  | .capture .place => .place
  | .capture .constant => .constant
  | _ => .caller

private structure TypeSelection where
  key : String
  selector? : Option String := none
  operation? : Option String := none
  deriving BEq, Hashable

private def plainLayouts (keys : List String) : List TypeSelection :=
  keys.map fun key => {key}

private def selectedImports (refs : List TypeSelection) (spell : String → String)
    (selectors : Array Json := #[]) :=
  refs.foldl (init := selectors) fun names ref =>
    match ref.selector? with
    | none => names
    | some label =>
      let target := spell ref.key
      if target == label then names else names.push (.arr #[.str label,.str target])

/-- The first braced read along a chain of syntax operands. -/
private inductive Interpolation
  | pending | defaulted | supplied
  deriving BEq, Hashable, Inhabited

private inductive TypeOperand where
  | word (value : Fixed)
  | name (refs : List (String × String))
  | value (layouts literal : List TypeSelection)

/-- One catalog selection can supply an amount at several later sites.
    Keep the roles independent of the member and field spellings. -/
private structure MemberAmount where
  site : Origin
  label : String
  field : String
  cells : List ((String × String) × String)
  deriving BEq, Hashable, Inhabited

private inductive AmountPart where
  | word (text : String)
  | member (price : MemberAmount)
  deriving BEq, Hashable, Inhabited

private abbrev Amount := List AmountPart

private structure Link where
  text : String
  members : List String := []
  reads : Constants := []
  /-- Numeric selections at the issuing call or default. -/
  amount? : Option Amount := none
  layouts : List TypeSelection := []
  /-- An expression defers its selected layouts. A caller who receives
      the expression can also read the literal names written beside them. -/
  expression? : Option (List TypeSelection) := none
  kind : Supply := .fixed
  /-- A static capture can turn a public operand into a catalog name. -/
  static? : Option Origin := none
  /-- A default can follow a chain of earlier bare inputs.
      Copying a marked name ends that chain. -/
  follows? : Option (List String) := none
  interpolation : Interpolation := .pending
  /-- A helper has applied this default. A public input with the
      same default may still be supplied independently. -/
  applied : Bool := false
  /-- The enclosing column that supplied this syntax operand. -/
  column? : Option String := none
  /-- An argument list supplied by an enclosing fragment. -/
  tuple? : Option (Nat × String) := none
  deriving BEq, Hashable, Inhabited

private def Link.argument (a : Link) := a.kind != .fixed

private abbrev Links := Std.HashMap String Link

/-- The same fragment can finish its caller, use an enclosing loop,
    or be expanded into the body of a separate worker. -/
private structure ReturnScope where
  inactive := false
  caller : Bool := false
  ordered : Bool := false
  worker? : Option (String × Origin × Nat) := none
  loop : Bool := false
  value : Bool := false
  arms : Bool := false
  edit : Bool := false
  deriving BEq, Hashable

private def ReturnScope.use (s : ReturnScope) (row : Json) :=
  let row := if s.edit then row.setObjVal! "in_edit" (.bool true) else row
  let row := if s.value then row.setObjVal! "in_value" (.bool true) else row
  let row := if s.loop then row.setObjVal! "in_loop" (.bool true) else row
  if s.worker?.isSome then row.setObjVal! "in_worker" (.bool true) else row

/-- The headers bind fixed words. Keep every other constant open,
    including a column that carries the word without an operand role. -/
private def residualCapture (path : CallPath) (v : Frame.DeclarationFamily.Capture) :=
  (v.binding matches .constant) &&
    (path.supplied v.formal || path.call?.get.any fun c => !c.constant v)

/-- An issued static word can still depend on a public input. Keep
    one open slot for each such symbol and its captured copies. -/
private def residualWords (path : CallPath) (call : IssuedCall)
    (sites : Array Frame.RowOrigin) : Frame.Substitution.Bindings := Id.run do
  let u := call.use
  let mut names : Frame.Substitution.Bindings := {}
  for v in u.values do
    unless residualCapture path v do continue
    let target := Frame.privateSymbol u.bindings[v.formal]!
    let source := match v.supplied?, call.site? with
      | some (text,role), _ =>
        if role.marks.any (fun (i,m) => i == 0 && m.width == text.length) then Frame.privateSymbol text else target
      | none, some site =>
        let text := ((site.text.toSubstring.drop v.start).take (v.stop-v.start)).toString
        if (site.origin.privateMark? (v.start+1) text).isSome then Frame.privateSymbol text else target
      | none, none => target
    let slot := names.getD source (marker (toString names.size))
    names := (names.insert source slot).insert target slot
  let collect := fun (words : Frame.Substitution.Bindings) (inputs : Frame.Substitution.Bindings)
      (keys : Frame.LocalKeys) =>
    keys.fold (init := words) fun words key role =>
      role.marks.foldl (init := words) fun words (offset,mark) =>
        if !((role.parameters.lookup offset).getD []).any (suppliedOperand path.root) then words else
        let addr := ((inputs.getD key "").drop offset).take mark.width
        if !addr.startsWith Frame.privateStem then words else
          words.insertIfNew (Frame.privateSymbol addr) (marker (toString words.size))
  names := collect names u.bindings u.keys
  for row in sites do
    if let some scope := row.fragment then names := collect names row.caller scope.keys
  return names

private def residualToken (names : Thunk Frame.Substitution.Bindings) (t : Token) : Token :=
  if !t.text.contains '#' then t else
  -- A selected catalog can retain a private symbol inside an ordinary token.
  let write := fun (part : String) => names.get.fold (init := part) fun s key slot => s.replace key slot
  if let .composed marks := t.role then
    Frame.RowBinding.compose t marks write fun _ _ part =>
      let word := write part
      (word,word == part)
  else
    let text := write t.text
    if text == t.text then t else {t with text,role := .ordinary}

private abbrev IssuedFields := Std.HashMap (Nat × Nat) (List MemberName)

private def rowsOn? (books : String → Frame.Codes) (path : CallPath) (call : IssuedCall)
    (lines : Array Nat) (compact : Bool) (columns : List Nat) :
    Option (Array Frame.RowOrigin × Array Token × CellAlternatives) := do
  let file := path.root.file
  let rows ← (call.rows columns lines).toOption
  let headers := if compact && path.multiple then call.headers.size + columns.length else 0
  let books? := some (books file)
  (issuedCells file rows headers (!path.closed) books?).toOption <|> do
    -- A still-open guard can select this arm. Leave the other
    -- controls and the supplying columns to ordinary expansion.
    guard (!path.closed)
    let holes := path.used.toList.foldl (init := ({} : Frame.Substitution.Bindings)) fun names k =>
      names.insert (marker (Frame.Family.roleKey k)) k
    let control := fun (r : Frame.ExpandedRow) => Frame.FamilyDirective.control? r.text.toSubstring.trimLeft
    let mut openRows := #[]
    let mut next := 0
    for i in [:rows.size] do
      if i < next then continue
      let r := rows[i]!
      if control r == some "if" && !(mentions holes {} r.text).isEmpty then
        -- IssuedCall.rows inserts an empty arm before the selected else.
        if rows[i+1]?.any (fun e => e.text.trim == "()") &&
            rows[i+2]?.any (fun e => control e == some "else") then next := i+3
        continue
      openRows := openRows.push r
    guard (openRows.size != rows.size)
    (issuedCells file openRows 0 (books? := books?)).toOption

/-- Each field keeps the lexical dot on the helper's row and the
    declaration selected by the caller at the issuing column. -/
private def fieldsOn (books : String → Frame.Codes) (path : CallPath) (call : IssuedCall) (lines : Array Nat)
    (compact : Bool) (columns : List Nat) : Option IssuedFields := do
  let file := path.root.file
  let (sites,ts,cells) ← rowsOn? books path call lines compact columns
  let mut fields := ({} : IssuedFields)
  for i in [1:ts.size] do
    let dot := ts[i-1]!
    unless dot.text == "." do continue
    let src := sites[dot.toSite.sourceLine-1]!
    unless src.statement? == call.use.family.statement? do continue
    -- An open ordinal still needs its symbolic choices.
    if (Frame.Logical.CodeScope.Formula.head? ts i).isSome then continue
    let value := ts[i]!
    let slot := (src.number,src.column dot.toSite.sourceColumn)
    let pos := (value.toSite.sourceLine,value.toSite.sourceColumn)
    let names := (cells.getD pos [value]).filterMap fun t => do
      -- A free leading word belongs to the caller outside the reviewed file.
      let who ← (Frame.ownerAt? sites t.toSite).map (·.file) <|> if path.closed then some file else none
      return ((who,sites[t.toSite.sourceLine-1]!.number),t.operandName.text)
    fields := fields.insert slot (if path.multiple then names.reverseAux (fields.getD slot []) else names)
  guard (!fields.isEmpty || !ts.any (·.text == "."))
  return fields

private def issuedFields? (books : String → Frame.Codes) (path : CallPath) (lines : Array Nat)
    (compact := false) (columns : List Nat := []) : Option IssuedFields := do
  guard ((path.selected || !columns.isEmpty) && path.closed)
  let invoked ← path.call?.get
  fieldsOn books path (invoked.withConstants path.root) lines compact columns

private def columnBinders (file : String) (raw : Array Token) : List String :=
  match Pass.finish (Frame.Family.binders true (written := true) <* expect "in")
      {path := file,tokens := Frame.rowTemplate raw,pos := 2} with
  | .ok (v,_) => v.names.toList
  | _ => []

/-- A protected caller column can pass through a syntax argument even
    when a loop normally shadows that input. Bind a symbolic cell with
    the same rules as an imported call. -/
private def callerColumns? (path : CallPath) (name : String) (templates : Thunk Source.FamilyMap)
    (columns : List Nat) (initial : α) (read : α → IssuedCall → α) (free : α → Bool) : Option α := do
  guard ((path.selected || !columns.isEmpty) && !path.closed)
  let file := path.root.file
  let binders := columnBinders file
  let outer := path.steps.getLast?.elim columns (·.columns)
  let bound := outer.flatMap fun i =>
    let (_,text) := path.root.selector i
    binders (text.toOption.getD #[])
  let quote := fun n => "`" ++ n ++ "`"
  let hole := fun n => "{" ++ n ++ "}"
  let formals := path.root.parameters.toList
  let assign := fun (keys : List String) => formals.map fun p =>
    let key := Frame.Family.roleKey p.key
    if !path.used.contains p.key then p.key else if keys.contains p.key then quote key else hole key
  let args := assign bound
  let root ← (CallPath.start path.root name templates).call?.get
  let plain? := path.reissue root args
  let add := fun (values : α) (offer : Option IssuedCall) => offer.elim values (read values)
  let mut values := add initial plain?
  -- When a helper owns the column, its issued binder retains the
  -- public slot even if the helper names that slot differently.
  let forwarded := if path.steps.isEmpty then [] else
    let rows := (plain?.bind fun c => (c.rows columns #[]).toOption).getD #[]
    rows.toList.flatMap fun r => binders ((lex file r.text.trimLeft 1).toOption.getD #[])
  let selected := formals.filter fun p => path.used.contains p.key &&
    (bound.contains p.key || forwarded.contains (hole (Frame.Family.roleKey p.key)))
  let names := (selected.map fun p => Frame.Family.roleKey p.key).eraseDups
  unless names.isEmpty do
    let tuple := fun (f : String → String) =>
      let text := String.intercalate "," (names.map f)
      if names.tail.isEmpty then text else "(" ++ text ++ ")"
    let header := "  static for " ++ tuple (hole ∘ quote) ++ " in [" ++ tuple (quote ∘ hole) ++ "]"
    let ambient := Frame.ExpandedRow.mk header {number := path.root.firstLine}
    values := add values (path.reissue root (assign (selected.map (·.key))) (some ambient))
  -- When the leading word comes from outside, an omission can still
  -- select a layout here. A caller can also pass a protected column itself.
  if free values then
    if path.optional then values := add values (path.issue true)
    for key in bound.eraseDups do
      unless Frame.Family.bracedName key do continue
      for (p,j) in formals.zipIdx do
        if path.used.contains p.key then
          values := add values (path.reissue root (args.set j key))
  return values

private def callerFields? (books : String → Frame.Codes) (path : CallPath) (name : String) (templates : Thunk Source.FamilyMap)
    (lines : Array Nat) (columns : List Nat := []) : Option IssuedFields := do
  let read := fun (fields : IssuedFields) call =>
    let issued := fieldsOn books {path with multiple := true} call lines true columns
    (issued.getD {}).fold (init := fields) fun m slot values => m.insert slot (values ++ m.getD slot [])
  callerColumns? path name templates columns {} read fun fields => fields.toList.any (·.2.isEmpty)

/-- A syntax input has a marked expression but emits no binding. Read it
    through a temporary initializer in the receiving row's scope. -/
private def TemplateDeclarations.IssuedCall.inputRow? (call : IssuedCall)
    (key : String) : Option Frame.ExpandedRow := do
  let site ← call.site?
  let u := call.use
  let value ← u.bindings[key]?
  let v : Frame.DeclarationFamily.Capture :=
    {formal := "", start := site.text.length, stop := site.text.length, binding := .value none,
     supplied? := some (value,u.keys.getD key {})}
  let env := Frame.FamilyFragment.captureInputs u
  return Frame.FamilyFragment.captured site {env with bindings := env.bindings.insert "" "_"} v

private def fieldBody (g : Frame.DeclarationFamily) :=
  let copied := fun (key text : String) =>
    let name := Frame.Family.roleKey text
    (g.parameters.takeWhile (·.key != key)).any fun p =>
      (p.input matches .text) && Frame.Family.roleKey p.key == name
  g.roles.isEmpty &&
    g.parameters.all (fun p => (p.input matches .text | .capture .place) &&
      p.default?.all (fun text => !p.input.captured && copied p.key text)) &&
    g.body.any fun s => s.contains '.' && s.contains '{'

/-- If an input is used only in an issued field, no separate matching
    column or spelling search is needed for it. -/
private def exclusiveFields? (books : String → Frame.Codes) (path : CallPath) (g : Frame.DeclarationFamily) : Option IssuedFields := do
  let names := g.parameters.filterMap fun p => if p.input.captured then none else some (Frame.Family.roleKey p.key)
  let mut lines := #[]
  let mut slots := []
  for j in [:g.body.size] do
    let src := g.body[j]!
    guard (!Frame.FamilyDirective.invokes src.toSubstring && !Frame.FamilyDirective.control src.toSubstring.trimLeft)
    let ts := Frame.rowTemplate (← (lex g.file src 1).toOption)
    if src.contains '{' then lines := lines.push j
    for i in [:ts.size] do
      let text := ts[i]!.text
      if text.contains '{' then
        guard (i > 0 && ts[i-1]!.text == "." && Frame.Family.bracedName text)
        slots := (g.firstLine+j,ts[i-1]!.column) :: slots
      else guard (!names.contains (Frame.Family.roleKey text))
  guard (!slots.isEmpty)
  let fields ← issuedFields? books path lines true
  guard (slots.all fields.contains)
  return fields

private abbrev TypeOperands := Std.HashMap String (List Fixed)

private def suppliedOrigin (file : String) (sites : Array Frame.RowOrigin) (t : Token) : Origin :=
  ((Frame.ownerAt? sites t.toSite).elim file (·.file),sites[t.toSite.sourceLine-1]!.number)

/-- A syntax operand can expand to an entire application. Each type
    argument takes its own supplier from the issued initializer. -/
private def projectedType? (file : String) (sites : Array Frame.RowOrigin)
    (ts : Array Token) : Option Fixed := do
  let site := suppliedOrigin file sites (← ts[0]?)
  let text := String.join (ts.toList.map (·.text))
  let mut roots := typeRoots [text]
  let mut refs := []
  for i in [:ts.size] do
    let name :: next := roots | break
    let (root,_) := Frame.Logical.signatureAt ts i
    unless Source.labelPath root.text == Source.labelPath name do continue
    let owner := (Frame.ownerAt? sites ts[i]!.toSite).elim file (·.file)
    refs := (owner,Source.labelPath name) :: refs
    roots := next
  guard roots.isEmpty
  return {site,text,refs? := some refs.reverse}

private def TypeOperands.record (names : TypeOperands) (key : String) (item : Fixed) :=
  let prior := names.getD key []
  if prior.any (fun a => a.site.1 == item.site.1 && a.text == item.text && a.refs? == item.refs?) then names
  else names.insert key (item :: prior)

/-- Keep the written suffix together when its issued name identifies the supplier. -/
private def initializerNames (text : String) (ts : Array Token) (used : String → Bool := fun _ => true) :=
  if !text.contains '{' then ts else
  computedSuffixes ts fun i stop =>
    let first := ts[i-1]!.column
    let key := if text.contains '\n' then
        Frame.DeclarationFamily.tokenText {path := "",tokens := ts,pos := i-1} (stop+1)
      else (text.drop (first-1)).take (ts[stop]!.endColumn-first)
    if used key then some key else none

private def codeTokens (site : Origin) (s : String) :=
  (lex site.1 s site.2).toOption.getD #[]

/-- Whole quoted terms retain their role. Within a joined name
    the binder can use a different spelling for each component. -/
private def mapJoinedNames (text : String) (read : String → String → String)
    (rest : String → String) : String := Id.run do
  let ts := (codeTokens ("",1) text).map fun t =>
    if t.text.front == '`' then {t with role := .composed []} else t
  let mut start := 1
  let mut out := ""
  for i in [:ts.size] do
    let head := ts[i]!.column
    if head < start || !Frame.Template.starts ts i then continue
    let (next,name) := Frame.Template.gather ts i "" (read ts[i]!.text)
    if next == i+1 then continue
    out := out ++ rest ((text.drop (start-1)).take (head-start)) ++ name
    start := ts[next-1]!.endColumn
  return out ++ rest (text.drop (start-1))

/-- A whole quote protects its name. Inside a longer spelling the
    same quote can refer to a static word or an iteration column. -/
private def joinedQuote (word : String) :=
  if word.front == '`' then Frame.Family.followsQuote word else word.contains '`'

private def issuedPieces (text : String) (exact bare : String → Bool) :=
  if !text.contains '`' then text else
  let read := fun (_ k : String) =>
    if k.front != '`' then k else
    if exact k then marker k else
    let name := Frame.Family.roleKey k
    if bare name then marker name else k
  mapJoinedNames text read id

private def staticSlots (f : Frame.DeclarationFamily) :=
  f.parameters.foldl (init := ({} : Keys)) fun keys p =>
    if p.input matches .capture .constant then keys.insert p.key p.key else keys

private def qualifiedPiece? (tokens : Array Token) (i : Nat) : Option String := do
  guard (i ≥ 2 && tokens[i-1]!.text == ".")
  let root := tokens[i-2]!.text
  let member := tokens[i]!.text
  guard (root.contains '{' || member.contains '{')
  return root ++ "." ++ member

private def initializerPairs (f : Frame.DeclarationFamily) (sites : Array Frame.RowOrigin)
    (known : TypeOperands) (text : String) (actual : Array Token) (annotation := false) (supplied := false)
    (leading := false) (columns : List Nat := []) : TypeOperands := Id.run do
  let slots := Core.deferredIndex fun _ => staticSlots f
  let text := issuedPieces text f.names.contains (fun k => slots.get.contains k)
  let .ok raw := lex f.file text 1 | return known
  let expected := initializerNames text (Frame.rowTemplate raw.pop)
  let selected := fun (key : String) =>
    key.contains '{' || f.parameters.any (fun p => p.key == key &&
      (!p.input.captured || (p.input matches .capture .constant) && (!annotation || key.front == '`')))
  -- A type uses the authored spelling even when a captured place on
  -- this row has a fresh identity with the same spelling.
  -- An unbound input can still be three tokens when no static row runs.
  let actual := if expected.size == actual.size then actual else Frame.rowTemplate actual
  let actual := actual.map (·.operandName)
  -- A supplied operand can occupy several tokens. Keep its neighbors
  -- in their original slots before pairing selections from the row.
  let actual := if actual.size ≤ expected.size || annotation then actual else Id.run do
    let mut row := #[]
    let mut pos := 0
    for k in expected, i in [:expected.size] do
      let some t := actual[pos]? | return actual
      if selected k.text then
        let start : Cursor := {path := f.file,tokens := actual,pos}
        let next? := expected[i+1]?
        let stop := next?.elim "<eof>" (·.text)
        let end_ := if next?.any (fun n => n.line > k.line || n.column > k.endColumn) then
          Frame.DeclarationFamily.endAt true start
        else ((Pass.finish (Frame.skipWord [stop]) start).toOption.map (·.2.pos)).getD pos
        if end_ > pos+1 then
          row := row.push {t with text := Frame.DeclarationFamily.tokenText start end_}
          pos := end_
          continue
      row := row.push t
      pos := pos+1
    return if pos == actual.size then row else actual
  let mut found := known
  if expected.size == actual.size then
    for k in expected, t in actual, i in [:expected.size] do
      let literal := !columns.isEmpty && columns.contains t.sourceLine &&
        (Frame.Family.bracedName k.text || Identifier.valid k.text)
      let single := literal || selected k.text
      let path? := qualifiedPiece? expected i
      unless single || path?.isSome do continue
      if supplied && (Frame.ownerAt? sites t.toSite).isNone then continue
      let static := leading && t.text.startsWith ("{" ++ Frame.privateStem)
      if leading && !static && (t.text.front == '{' || t.text.startsWith "`{") then
        found := found.record k.text {site := suppliedOrigin f.file sites t,text := t.text,emitted := true,refs? := some []}
        continue
      let word := Source.labelPath t.text
      -- A fixed prefix can select several layouts through a residual word.
      let residual := word.front != '{' && word.contains '{'
      unless static || residual || (word.splitOn ".").all (Identifier.valid · true) do continue
      if single then
        let site := suppliedOrigin f.file sites t
        found := found.record k.text {site,text := t.text,refs? := some [(site.1,word)],literal,openWord := static}
      -- A selected module and its member belong to the same row.
      -- The head supplies the file that binds the whole name.
      if let some path := path? then
        let root := actual[i-2]!
        let site := suppliedOrigin f.file sites root
        let text := root.text ++ "." ++ t.text
        found := found.record path {site,text,refs? := some [(site.1,Source.labelPath text)]}
    return found
  if annotation then
    let some item := projectedType? f.file sites actual | return known
    return known.record text item
  -- A single word in a default can supply several type arguments.
  let split := fun (ts : Array Token) => ts.flatMap fun t =>
    if t.text == ">>" then #[{t with text := ">"},{t with text := ">"}] else #[t]
  let keys := split expected
  let ts := split actual
  let mut pos := 0
  for i in [:keys.size] do
    let k := keys[i]!.text
    let some t := ts[pos]? | return known
    if selected k then
      let stop := keys[i+1]?.elim "" (·.text)
      let mut end_ := pos+1
      if stop matches ">" | "," | "." | "]" then
        let .ok (_,c) := Pass.finish (Frame.declaredWord [stop]) {path := f.file,tokens := ts,pos} | return known
        end_ := c.pos
      let some item := projectedType? f.file sites (ts.extract pos end_) | return known
      found := found.record k item
      pos := end_
    else
      unless t.text == k || f.parameters.any (fun p => p.key == k) do return known
      pos := pos+1
  return if pos == ts.size then found else known

/-- Keep only the annotated or defaulted bindings. A fixed static
    input already has a binding in the call headers. A syntax default
    already has a marked expression even though it emits no binding. -/
private def initializerRows (call : IssuedCall) (site : Frame.ExpandedRow) :
    Array Frame.ExpandedRow × Array (Option String × Option String) := Id.run do
  let u := call.use
  let env := Frame.FamilyFragment.captureInputs u
  let mut rows := call.headers
  let mut operands := #[]
  for v in u.values, i in [:u.values.size] do
    let ty? := match v.binding with
      | .value (some ty) =>
        if Identifier.valid ty.val && !u.family.parameters.any (fun p => p.key == ty.val && !p.input.captured)
          then none else some ty.val
      | _ => none
    let d? := (u.omitted.find? (·.captureIndex? == some i)).map (·.source)
    if ty?.isNone && d?.isNone then continue
    let v := if v.binding matches .constant then {v with binding := .value none} else v
    rows := rows.push (Frame.FamilyFragment.captured site env v)
    operands := operands.push (ty?,d?)
  for p in u.omitted do
    if p.captureIndex?.isSome then continue
    let some row := call.inputRow? p.key | continue
    rows := rows.push row
    operands := operands.push (none,some p.source)
  return (rows,operands)

/-- A caller can replace syntax or supply another list. Static words
    already retain their slots in the issued selector. -/
private def openSyntax (path : CallPath) :=
  path.optional || !path.closed && path.root.parameters.any fun p =>
    !p.input.captured && path.used.contains p.key

/-- An override can lengthen a default list. To exclude every call,
    replay retained tests and their static words without column values. -/
private def inactiveHeaders (root : Frame.DeclarationFamily) (rows : Array Frame.ExpandedRow) : Bool := Id.run do
  let file := root.file
  let mut values := {}
  for row in rows, i in [:rows.size] do
    let text := row.text.trim
    match Frame.FamilyDirective.control? text.toSubstring with
    | some "if" | some "let" | some "for" =>
      let code := lex file row.text 1
      -- An override can change the test or rename a column to shadow
      -- an earlier word. The substituted spelling alone cannot settle it.
      let open_ := code.toOption.any fun ts => ts.any fun t =>
        ((row.origin.token t.column).operandUses row.origin t.column).any (suppliedOperand root)
      if open_ then
        values := {}
        continue
      match Frame.FamilyDirective.read file code values (.pure (.ok {})) none with
      | .ok (.binding k v) => values := values.insert k v
      | .ok (.rows _ (some enabled)) =>
        -- IssuedCall.rows puts an empty body between paired controls.
        let alt := rows[i+2]?.any fun r =>
          Frame.FamilyDirective.control? r.text.toSubstring.trimLeft == some "else"
        if enabled == alt then return true
      | .ok (.rows list none) =>
        let bound := list.names.map Frame.Family.roleKey
        values := values.filter fun key _ => !bound.contains (Frame.Family.roleKey key)
      | .error _ => values := {}
    | _ => pure ()
  return false

/-- A symbolic word or condition can admit a branch. An ordinary
    list still needs its original input and supplier. -/
private def statementControl? (root : Frame.DeclarationFamily) (rows : Array Frame.ExpandedRow) :=
  let control := rows.any fun row =>
    let op := Frame.FamilyDirective.control? row.text.toSubstring.trimLeft
    op == some "if" || op == some "let"
  if control then some root else none

private structure DefaultRow where
  sites : Array Frame.RowOrigin
  tokens : Array Token
  offered : Bool

private structure IssuedDefaults where
  inactive := false
  types : TypeOperands := {}
  fixed? : Option (Thunk TypeOperands) := none
  defaults : Std.HashMap String (List DefaultRow) := {}

private def guardedRows (rows : Array Frame.ExpandedRow) :=
  rows.any (fun row => Frame.FamilyDirective.control? row.text.toSubstring.trimLeft == some "if")

/-- A default and a forwarded operand use the same rows and tests.
    On an open path retain each tested cell's original supplier. -/
private def guardedCall (path : CallPath) (aliases := false) :=
  let filtered? := path.guarded?.filter fun src => src.get.any fun node =>
    if aliases then (statementControl? path.root node.headers).isSome else guardedRows node.headers
  filtered?.getD path.call?

/-- Token line identifies the receiving slot. A selected token's source
    site instead identifies the column that supplied it. -/
private def issuedInitializers? (codes : String → Frame.Codes) (path : CallPath)
    (assigned? : Option Invocation := none) : Option IssuedDefaults := do
  let file := path.root.file
  let invoked ← assigned? <|> (if path.closed then path.call? else guardedCall path).get
  let site ← invoked.site?
  -- Keep both arms of an unbound test in a supplied list. The
  -- binder still evaluates conditions fixed by that same row.
  let offered := assigned?.isSome
  let call := if offered then invoked.inputCall else invoked.withConstants path.root
  -- One row can supply a literal where another supplies an open word.
  -- Issue the expression with its own columns before reading its uses.
  let cells := if path.multiple && !offered then call.use.values.filter (residualCapture path) else #[]
  let bindings := cells.map fun v =>
    Frame.FamilyFragment.captured site (Frame.FamilyFragment.captureInputs call.use) {v with binding := .value none}
  let (rows,operands) := initializerRows {call with headers := call.headers ++ bindings} site
  let control? := if offered then statementControl? path.root call.headers else
    if !path.closed && guardedRows rows then some path.root else none
  let headers := if path.multiple then call.headers.size else 0
  let (sites,ts,_,raw) ← (issuedSpelling file rows headers true (some (codes file)) assigned?
    (guarded? := control?) (openRows := false)).toOption
  let words := Thunk.mk fun _ => if offered then {} else residualWords path call sites
  let first := call.headers.size + 1
  let offset := first + cells.size
  let mut bound := words
  let mut defaults : Std.HashMap String (List DefaultRow) := {}
  let mut found := {}
  let mut start := 0
  for j in [:ts.size] do
    let line := ts[j]!.line
    if line < first || ts[j]!.text == "<eof>" then continue
    if j == 0 || ts[j-1]!.line != line then start := j
    if ts[j+1]?.any (fun t => t.line == line && t.text != "<eof>") then continue
    let group := ts.extract start (j+1)
    let some split := group.findIdx? (·.text == ":=") | continue
    if h : line-first < cells.size then
      if line == first then bound := words
      let k := Frame.privateSymbol call.use.bindings[cells[line-first].formal]!
      let actual := group.extract (split+1) group.size
      let open_ := actual.any (suppliedToken path.root sites)
      let value? := if open_ then none else
        let terms := actual.map (residualToken bound)
        (Frame.StaticWord.initializer {codes := .pure (.ok (codes file))} file terms group[split]!.toSite).toOption
      -- The next capture reads this visit's fresh local. An embedded
      -- selector can still use the address from the original call.
      let value := value?.getD words.get[k]!
      bound := .pure ((bound.get.insert k value).insert group[0]!.text value)
      continue
    let (ty?,d?) := operands[line-offset]!
    if let some ty := ty? then
      if let some colon := group.findIdx? (·.text == ":") then
        let actual := (group.extract (colon+1) split).map (residualToken bound)
        found := initializerPairs call.use.family sites found ty actual true
    if let some d := d? then
      let actual := group.extract (split+1) group.size
      -- A catalog reads the authored name of a marked cell. An
      -- indexed place with that name still uses its private slot.
      let actual := actual.mapIdx fun i t =>
        let t := residualToken bound t
        if t.role matches .ordinary then t else
          let root := t.operandName
          if (Frame.CodeLabel.written? root.text actual (i+1) 2).isSome then root else t
      found := initializerPairs call.use.family sites found d actual (supplied := offered)
      if actual.any (fun t => t.text == "::" || t.text == "[") then
        defaults := defaults.insert d (⟨sites,actual,offered⟩ :: defaults.getD d [])
  -- Computing a name consumes its arithmetic operands. Preserve
  -- their token sites so a forwarded catalog keeps its supplier.
  for i in [:raw.size] do
    unless Frame.Logical.CodeScope.Formula.opener raw i do continue
    let line := raw[i]!.line
    if line < offset then continue
    let some d := operands[line-offset]!.2 | continue
    let stop := Frame.Logical.Calls.through raw.size (fun j => raw[j]!.text != "}") (i+1)
    let amount := raw.extract (i+1) stop
    if amount.any (fun t => t.text == "::" || t.text == "[") then
      defaults := defaults.insert d (⟨sites,amount.map (residualToken words),offered⟩ :: defaults.getD d [])
  let types := if path.multiple then found.map fun _ values => values.reverse else found
  let inactive := !operands.isEmpty &&
    !ts.any (fun t => t.line >= offset && t.text == ":=") &&
    (path.closed || inactiveHeaders path.root call.headers)
  return {types,defaults,inactive}

/-- A public spelling can select a different column even if it never
    reaches this helper. Each issued row retains its own token sites. -/
private def offeredDefaults (codes : String → Frame.Codes) (path : CallPath)
    (original : IssuedDefaults) : IssuedDefaults := Id.run do
  if original.inactive || !path.selected || !openSyntax path then return original
  let some node := path.marked?.bind Thunk.get <|> path.call?.get | return original
  let formals := placeholders node.use.family
  unless node.use.omitted.any (fun p => p.source.contains '{' ||
      !(mentions formals.get {} p.source).isEmpty) do return original
  let mut defaults := original.defaults
  let mut types := original.types
  for c in path.listCalls node #[] do
    let some issued := issuedInitializers? codes path (some c) | continue
    defaults := issued.defaults.fold (init := defaults) fun ds text rows =>
      ds.insert text (rows ++ ds.getD text [])
    types := issued.types.fold (init := types) fun ts text items =>
      items.foldl (fun ts item => ts.record text item) ts
  return {original with defaults,types}

/-- When annotations and defaults consume all syntax, their issued
    types settle the layout. A catalog or body use can read another name. -/
private def initializerBody (g : Frame.DeclarationFamily) :=
  let words := placeholders g
  g.roles.isEmpty && g.parameters.any (fun p => !p.input.captured) &&
    !g.parameters.any (fun p => match p.input with
      | .capture (.value (some ty)) => ty.val.contains ':'
      | _ => false) &&
    g.body.all (fun row =>
      !row.contains '{' && !Frame.FamilyDirective.invokes row.toSubstring &&
      !(mentions words.get {} row).any fun k =>
        g.parameters.any (fun p => p.key == k && !p.input.captured))

private abbrev ColumnOffer := List String × Option String × List String

/-- An intervening helper can rebind a quoted operand at another slot. -/
private structure OperandRelay where
  /-- Keep the column's supplier through an intervening helper. -/
  names : Std.HashMap String Origin
  offers : Array ColumnOffer

private structure Passed where
  columnNames : List String
  relay? : Option OperandRelay
  pending : List String
  plan? : Option ControlPlan
  target : ReturnScope
  arguments : Captured
  links : Links
  dispatch? : Option (Captured × Links)
  /-- Explicit columns in the caller's row survive an intervening call. -/
  slots : Captured
  tuplePath? : Option CallPath := none
  callPath? : Option CallPath
  initializerChoices? : Option (Thunk IssuedDefaults)
  fieldChoices? : Option IssuedFields

private structure Actual where
  implicit : Bool
  syntax? : Option Fixed
  operand : Link
  deriving BEq, Hashable

private inductive RowOperand where
  | column (key : String)
  | supplied (value : Actual)
  | capture (source : String) (reads : Constants)

/-- Repeated calls can copy an earlier default or select a whole
    input with the same letters. Use the binder's marks for reuse. -/
private def selectedInputs (path? : Option CallPath) (actuals : List Actual) :
    List (String × Nat × String) := Id.run do
  unless actuals.any (fun a => a.operand.interpolation != .pending && a.syntax?.isSome) do return []
  let some call := path?.bind (·.issue true) | return []
  let mut names := []
  for p in call.use.family.parameters do
    if p.input.captured then continue
    let some key := call.use.keys[p.key]? | continue
    for (i,m) in key.holes do
      if let some spelling := m.spelling? then names := (p.key,i,spelling) :: names
  return names

private abbrev UseId := Origin × List Actual × List (String × Option Fixed) ×
  Option Projection × Option String × ReturnScope × Option (Origin × List CallStep) × List (String × Nat × String) × List String × List String
private abbrev Operand := Frame.DeclarationFamily.Operand

private abbrev Observed := List (Array Token × Int)

/-- Several expanded signatures can share a source line. Use the
    resolved name in its lexical table when reusing a contract. -/
private structure Selection where
  file : String
  name : String
  varies : Bool
  family : Frame.DeclarationFamily

private structure Traversed where
  marked : Bool
  site : Origin
  table : String

private structure IndexedRead where
  name : String
  ty : String
  traversal? : Option Traversed := none
  target? : Option (String × String) := none
  member? : Option String := none

private abbrev BodyRead := Observed × List IndexedRead × Option TypeOperands × Bool
private structure BodySite where
  root : Origin
  subject : String
  steps : List CallStep
  issuer? : Option (Origin × List CallStep)
  inputs : List String
  operators : List (String × String)
  optional : Bool
  deriving BEq, Hashable

private def BodySite.ofPath (subject : String) (p : CallPath) : BodySite :=
  ⟨p.root.definitionId,subject,p.steps,p.issuer?,p.used.toList,p.operators.toList,p.optional⟩

private abbrev CatalogChoices := List (String × List String)

private structure BodyReads where
  rows : Std.HashMap (Nat × List Nat × Bool × Bool × CatalogChoices) BodyRead := {}
  operands : Bool := false

private structure Report where
  row : Json
  callee? : Option ExpansionTarget := none
  cells : Constants := []
  /-- Operand names that affect an input requirement, an applied
      default, a nested choice or an assembly guard. -/
  required? : Option (Std.HashSet String) := none
  layouts : List TypeSelection := []
  rowInputs : List IndexedRead := []

/-- Materialize the suppliers once, before looking up individual names. -/
private structure CellSites where
  defaults : List Origin := []
  cells : Std.HashMap String (List Origin) := {}

private def CellSites.read (sites : CellSites) (name : String) :=
  if sites.cells.isEmpty then sites.defaults else (sites.cells.getD name sites.defaults).reverse

private structure CellSource where
  home : Origin
  inputs : Array (Option String) := #[]
  varying : Array Origin := #[]
  words : Array (Nat × Fixed) := #[]
  caller : Array (Nat × String) := #[]

private structure ColumnSites where
  assignment? : Option Frame.Family := none
  home : Origin := ("",0)
  rows : Scopes := {}
  inputs : Captured := {}
  cells : Array (Thunk (Option (Array (Thunk CellSource)))) := #[]
  publicRows? : TemplateDeclarations.Scope → Option (Array (Thunk CellSource)) := fun _ => none
  margins : Thunk (Array (Option Nat)) := .pure #[]

/-- Dispatch belongs to the invoking fragment. A forwarded argument
    list uses bindings at the site that supplied it. -/
private structure OperandScope where
  family : Frame.DeclarationFamily
  line : Nat
  early : Captured
  route : Thunk Links
  local_ : Captured
  links : Thunk Links
  inputs : Thunk Keys
  loops : List Frame.Family
  dispatch : List Frame.Family
  procedural : Bool
  sites : Thunk ColumnSites
  inDefault := false

private structure WorkerBindings where
  operands : Std.HashSet String := {}
  roles : List Fixed := []
  receiver? : Option Origin := none

private abbrev OperandIssue := Origin × String × List CallStep × Array ColumnOffer ×
  List (String × String × Bool) × Bool
private abbrev IssuedCell := String × Option Fixed
private abbrev IssuedSlots := Array (List IssuedCell)

private abbrev LayoutRead := List TypeSelection → List TypeSelection
private abbrev InputFields := String → Thunk (Option LayoutRead)

private structure Reads extends Generated where
  inputFields : Std.HashMap (Origin × String × List CallStep) InputFields := {}
  operandIssues : Std.HashMap OperandIssue IssuedSlots := {}
  fieldCalls : Std.HashMap (List CallStep) IssuedFields := {}
  workerCalls : Std.HashMap (List CallStep × String × List String) WorkerBindings := {}
  openNames : List (Origin × String) := []
  offers : List Selection := []
  tuples : Array OperandScope := #[]
  workerRoles : Std.HashMap Origin Frame.PlaceTypes := {}
  localTypes? : Option (Nat → String → Bool) := none
  localCodes? : Option (Nat → String → Bool) := none
  localTables? : Option (Nat → String → Bool) := none
  delegated : Bool := false
  typedPatterns : Std.HashMap Nat SelectedPattern := {}
  /-- Reuse the report across this file. Visit it once per public template. -/
  reports : Std.HashMap UseId (String × Report) := {}
  initializers : Std.HashMap (Origin × List CallStep) (Thunk IssuedDefaults) := {}
  prices : Std.HashSet (Origin × List CallStep × List String) := {}
  captures : Std.HashMap (BodySite × List (String × String)) (List (String × RowOperand)) := {}
  statements : Std.HashMap BodySite BodyReads := {}
  clauses : Std.HashMap Origin (Option Scopes) := {}
  rowInputs : List IndexedRead := []
  cells : Constants := []
  signatures : Array Selection := #[]
  methods : Array (String × String) := #[]
  workers : Array (String × String) := #[]
  alternateNames : List MemberName := []
  /-- A projected visit can replace these headings before their types are needed. -/
  types : List (Thunk (List TypeSelection)) := []
  layouts : List TypeSelection := []
  expansions : Array StepUse := #[]

private def Fixed.indexed (a : Fixed) :=
  a.text.back == ']' || a.column?.any (·.2.back == ']') ||
    a.text.front == '(' && a.text.back == ')' && a.text.contains '['

private def Fixed.memberInput (a : Fixed) :=
  Vive.Text.hasPair a.text ':' || a.column?.any (fun p => Vive.Text.hasPair p.2 ':')

private def Fixed.refs (a : Fixed) :=
  a.refs?.getD ((typeRoots [Frame.TypeNames.expandNotation a.text]).map fun n => (a.site.1,n))

private def markers (keys : Std.HashMap String α) : Frame.Substitution.Bindings :=
  keys.map fun key _ => marker key

private def input? (args : Std.HashMap String α) (key : String) :=
  args[key]? <|> if key.front == '{' then Frame.Family.explicit? args (Frame.Family.unbraced key) else none

private def leadingName (name : String) :=
  if name.front == '{' then (name.takeWhile (· != '}')).push '}' else
    name.takeWhile fun c => c != '.' && c != ':'

private def bitsOwner? (name : String) :=
  if name.endsWith ".from_bits" then some (name.dropRight ".from_bits".length) else none

private def Fixed.workerSuffix? (arg : Fixed) (suffix : String) :=
  if suffix.isEmpty then arg.workerRole? else arg.workerRole?.map fun w =>
    let append := fun (p : MemberName) => (p.1,p.2 ++ suffix)
    {w with chosen := append w.chosen,literal := append w.literal}

/-- A known input can still have no fixed argument. Keep it distinct
    from an unbound name in the lexical file. -/
private def suppliedPath? (args : Captured) (root name : String) :=
  (input? args root).map fun supplied => (supplied.filter (!·.emitted)).map fun a =>
    if name == root then a else
    let text := if root.front == '{' then name.replace root a.text else a.text ++ name.drop root.length
    let refs? := if bitsOwner? name == some root then a.refs? else none
    {site := a.site,text,refs?,siblings := a.siblings,place? := a.place?,spelling? := a.spelling?.filter (·.caller),
     workerRole? := a.workerSuffix? (name.drop root.length)}

private def compoundType (text : String) :=
  text.front == '&' || text.contains '[' || text.contains '<'

private def boundTypes (args : Captured) (text : String) (lookup : String → Option Fixed) :=
  (typeRoots [(bitsOwner? text).getD text] args.contains).flatMap fun n =>
    (lookup n).toList.flatMap Fixed.refs

/-- A supplied whole cell reads its default. A name composed with
    an overridable component still selects other lexical declarations. -/
private def selectedCells (site : Origin) (args : Captured) (text : String) (known : Keys) : String := Id.run do
  let .ok ts := lex site.1 text site.2 | return Frame.Substitution.text text known
  let tokens := Frame.rowTemplate ts
  let fixed := Thunk.mk fun _ => args.filterMap fun _ v => (v.filter (·.literal)).map (·.text)
  let (out,rest) := Frame.DeclarationFamily.tokenSpan {path := site.1,tokens} (tokens.size-1) ("","") fun (out,rest) t gap =>
    let rest := if gap then rest.push ' ' else rest
    if t.text.contains '{' && !Frame.Family.bracedName t.text then
      (out ++ Frame.Substitution.text rest known ++ Frame.Substitution.text t.text fixed.get,"")
    else (out,rest ++ t.text)
  return out ++ Frame.Substitution.text rest known

/-- In `Cell<Item>`, the constructor and its argument can come from
    different files. Keep each type's scope when forwarding the expression. -/
private def fixedName (site : Origin) (args : Captured) (text : String) : Option Fixed :=
  let lookup := fun (name : String) =>
    ((args[name]? <|> suppliedPath? args (leadingName name) name).getD (some {site,text := name})).filter (!·.emitted)
  if !compoundType text then lookup text else
  let known := args.filterMap fun _ value => value.map (·.text)
  let refs := boundTypes args text lookup
  let root := if text.front == '&' then (text.drop 1).trimLeft else text
  let root := (leadingName root).takeWhile (· != '[')
  let owner? := (lookup root).map fun a => a.workerRole?.elim a.site (·.chosen.1)
  let text := if text.front == '[' && text.contains '{' then selectedCells site args text known
    else Frame.Substitution.text text known
  let workerRole? := (owner?.filter (· != site)).map fun owner =>
    let name := (owner,text)
    ({literal := name,chosen := name,alias := false} : RoleSource)
  some {site,text,refs? := some refs,workerRole?}

private structure LayoutScope where
  site? : Option Nat := none
  worker? : Option Heading := none
  names : Std.TreeMap String (List String) := {}
  deriving Inhabited

private structure Review extends Source.HeaderBindings where
  /-- Public syntax roles used as names of enclosing statement columns. -/
  columnNames : Thunk (List String) := .pure []
  parameters : Array Frame.TemplateFormal
  pending : List String := []
  tuplePath? : Option CallPath := none
  callPath : Thunk (Option CallPath) := .pure none
  initializerChoices? : Option (Thunk IssuedDefaults) := none
  priced := false
  interval? : Option (String → Option SlotRule) := none
  tables : String → Frame.TableScope
  plan? : Option ControlPlan := none
  place : String → String → Bool := fun _ _ => false
  tableSibling : String → String → Bool := fun _ _ => false
  issuedFields : String → String → String → String → List TemplateDeclarations.IssuedField := fun _ _ _ _ => []
  sibling : String → String → Bool := fun _ _ => false
  names : String → Source.FileExports
  display : String → String
  shapes : Frame.RecordShapes
  headers : Thunk Source.Headers.Products
  subject : String
  layout : LayoutScope := {}
  hasTypes : Thunk Bool
  hasCatalogs : Thunk Bool
  supplied : Links := {}

private abbrev Review.callPath? (b : Review) := b.callPath.get

private def Review.issuedBindings? (view : Review) (site : Origin) : Option Frame.Substitution.Bindings := do
  let path ← view.callPath?
  let call ← path.marked?.bind Thunk.get
  guard (call.use.family.definitionId == site)
  return call.use.bindings

/-- A public syntax input can supply a member together with a column.
    Fixed names and captured words have no such alternative. -/
private def Review.syntaxInput (b : Review) (slot : String) :=
  if !Frame.Family.bracedName slot then false else
  let link := input? b.supplied slot
  link.all (·.kind == .caller) && b.parameters.any fun p =>
    !p.input.captured && (marker p.key == slot || link.any fun a => marker p.key == marker a.text)

/-- A name returned by `nameof` belongs to the declaration that
    captured it, even when the next helper receives syntax. -/
private def Review.staticOrigin? (b : Review) (text : String) : Option Origin := do
  guard (text.front == '{')
  let key := leadingName text
  if let some a := input? b.supplied key then return ← a.static?
  guard (b.parameters.any fun p => (p.input matches .capture .constant) && marker p.key == key)
  return (← b.callPath?).root.definitionId

private def Review.hasStaticInput (b : Review) :=
  if b.supplied.isEmpty then b.parameters.any (fun p => p.input matches .capture .constant)
  else b.supplied.values.any (·.static?.isSome)

private def Review.issuedBooks (b : Review) (file : String) : Frame.Codes :=
  {b.books file with declaration? := fun owner => some (b.names owner)}

/-- Review a deferred hole with the operand that receives its assignment. -/
private def Review.unassigned (b : Review) (text : String) :=
  let missing := fun name => b.pending.contains (marker name)
  (holeNames text).any fun name =>
    missing name || (input? b.supplied (marker name)).any fun a => (holeNames a.text).any missing

private def scalar? (codes : Frame.Codes) (t : Token) (r : Frame.CodeLabel) : Option Int := do
  let #[v] ← (codes.expand #[] t r.family r.member r.read (some (Frame.CodeColumns.unsignedCell codes))).toOption
    | none
  v.text.toInt?

/-- Resolve fixed scalar reads in their lexical catalog. -/
private def scalarReads (b : Review) (origin : Origin) (at? : Token → Option (String × Fixed))
    (ts : Array Token) : Observed := Id.run do
  let file := origin.1
  let mut items := []
  for j in [:ts.size] do
    if j > 0 && [".","::"].contains ts[j-1]!.text then continue
    let first := ts[j]!
    unless first.text.contains ':' || first.text.contains '.' || ts[j+1]?.any (fun t => [".","::"].contains t.text) do continue
    if first.text matches "." | "::" | "}" then continue
    let some (key,scope) := at? first | continue
    let codes := b.books scope.site.1
    let some label := Frame.Codes.codeAt? scope.text ts j codes | continue
    if b.sibling first.text label.family || scope.siblings.contains label.family then continue
    let stop := j+1+label.extra
    if Frame.Logical.CodeScope.Formula.opener ts stop && Frame.Template.adjacent ts (stop-1) then continue
    let some n := scalar? codes first label | continue
    let written := ts.extract j stop
    -- When two files use the same name, keep the caller's parameter.
    let term := written.set! 0 {first with text := if scope.site.1 == file then scope.text else key}
    items := (term,n) :: items
  return items

private def codeReads (b : Review) (origin : Origin) (known : Thunk Captured)
    (ts : Array Token) : Observed :=
  scalarReads b origin (fun t => (fixedName origin known.get t.text).map (t.text,·)) ts

/-- Resolve a size where the argument is supplied. Later columns are
    replaced first so earlier token positions stay valid. -/
private def codeValuesAt (word : String) (values : Observed) :=
  values.foldl (init := word) fun s (term,n) =>
    s.take (term[0]!.column - 1) ++ toString n ++ s.drop (term.back!.endColumn - 1)

private def codeValues (b : Review) (site : Origin) (args : Thunk Captured) (word : String) :=
  if !word.contains ':' then word else
  codeValuesAt word (codeReads b site args (codeTokens site word))

/-- An open column keeps its hole beside a fixed bare or quoted input. -/
private def operandBindings (args : Captured) (keep : Fixed → Bool) : Frame.Substitution.Bindings :=
  args.filterMap fun k arg =>
    match arg with
    | some a => if keep a then some a.text else none
    -- A quoted key is the last lookup. Mapping it to a quoted hole
    -- would redirect an open plain hole on the next substitution.
    | none => if k.front == '`' then none else some (marker k)

private def literals (args : Captured) := operandBindings args (·.literal)

private def bound (fixed : Frame.Substitution.Bindings) (text : String) :=
  if fixed.isEmpty || !text.contains '{' then text else Frame.Substitution.text text fixed

private def bindLiterals (args : Captured) (text : String) :=
  if text.contains '{' then bound (literals args) text else text

/-- A list in a nested call can still forward an open syntax input. -/
private def fixedList (args : Captured) (key : String) : Bool :=
  key.front == '[' &&
    let slots := args.filterMap fun n a => if a.any (·.literal) then none else some n
    (Frame.Substitution.scan key slots 0 0 ⟨"",{number := 0}⟩).origin.changes.isEmpty

private def argument? (args : Captured) (key : String) :=
  (input? args key).join.filter (!·.emitted)

/-- The first component of an assembled marker supplies its caller scope. -/
private def rangeKey? (args : Captured) (text : String) : Option String := do
  guard (!args.isEmpty && text != ".." && (text.back == '.' || text.back == '}' || text.front == '{'))
  let stop := if text.front == '{' then text.next (Frame.Substitution.holeEnd text 0)
    else (Frame.Substitution.step text {} 0 .bare).stop
  guard (stop.byteIdx < text.utf8ByteSize)
  let first := text.extract 0 stop
  guard (first == "." || (argument? args first).any (·.text == "."))
  let dots := args.filterMap fun _ a => (a.filter (·.text == ".")).map (·.text)
  guard (Frame.Substitution.text text dots == "..")
  return first

private def spellingPart? (arg : Fixed) (hint : Spelling) : Option MemberName :=
  if !hint.exact then hint.whole? else
  if arg.text.front != '`' then none else
  if hint.lexical then some (arg.site,Source.memberName arg.text)
  else hint.whole?

/-- An issued hole beside a whole input can supply a different
    operand in a computed suffix. A declared slot takes precedence. -/
private def formulaSlots (args : Captured) (fixed : Keys) (assigned := false) :=
  args.fold (init := fixed) fun keys k arg =>
    let part? := arg.bind fun a => (a.spelling?.filter (·.openPart)).bind fun hint =>
      spellingPart? a hint <|> if hint.component && !assigned then some (a.site,marker k) else none
    part?.elim keys fun part => keys.insertIfNew (marker k) part.2

private def nameParts (args : Captured) (fixed : Keys) :=
  args.fold (init := fixed) fun names k value =>
    value.elim names fun a => a.spelling?.elim names fun hint =>
      if hint.component then names.insert k (marker k)
      else (spellingPart? a hint).elim names (names.insert k ·.2)

private def hasSpelling (args : Captured) :=
  args.fold (init := false) fun found _ v => found || v.any (·.spelling?.isSome)

private def assembled? (hint? : Option Spelling) (value rest : String) : Option MemberName := do
  let hint ← hint?
  guard (!hint.late.isEmpty && !rest.isEmpty && rest.front != '.')
  let text := value ++ rest
  let name := leadingName text
  let (_,site,replacement) ← hint.late.find? fun (k,_,_) => k.all fun key =>
    key == name || hint.openPart && key.endsWith (leadingName rest)
  return (site,replacement ++ text.drop name.length)

private def slotPrefix (inputs : Std.HashMap String α) (name : String) :=
  if name.front == '{' || name.back != '}' then name else
  let head := name.takeWhile (· != '{')
  if inputs.contains head then marker head ++ name.drop head.length else name

private def slotName (inputs : Captured) (name : String) :=
  let name := if inputs.isEmpty then name else issuedPieces name inputs.contains fun _ => false
  slotPrefix inputs name

/-- A leading syntax slot supplies the name's scope as well as its
    text. A literal prefix such as `Tint_` keeps the lexical scope. -/
private def catalogName (site : Origin) (inputs : Captured) (name : String) : Option Fixed := do
  let name := slotName inputs name
  if name.front != '{' then
    let arg ← fixedName site inputs name
    return {arg with text := Source.labelPath arg.text}
  let root := leadingName name
  let arg ← argument? inputs root
  -- An exact syntax slot consumes its braces even inside a larger name.
  let selected? := arg.spelling?.bind fun s =>
    if s.exact && name == root then none else spellingPart? arg s
  let (owner,text) := selected?.getD (arg.site,arg.text)
  let rest := name.drop root.length
  let suffix := if rest.contains '{' then
    let parts := nameParts inputs (literals inputs)
    bound (parts.insert root text) rest
    else rest
  let (site,text) := (assembled? arg.spelling? text suffix).getD (owner,text ++ suffix)
  return {arg with site,text := Source.labelPath text,workerRole? := arg.workerSuffix? suffix}

private def rowSources (product : Bool) (pattern : String) (earlier : Bool → Array String)
    (visible : Source.FileExports) :=
  let nominals := fun _ : Unit =>
    visible.nominals.keys.toArray ++ (earlier true).filter (!visible.nominals.contains ·)
  if product then nominals ()
  else if pattern.back == ')' then
    -- A default can supply a composed name and the opening together.
    -- Keep its literal suffix for matching. Bound rows check the result.
    let suffix := pattern.drop (pattern.takeWhile (· != '(')).trimRight.length
    (nominals ()).map (· ++ suffix)
  else visible.codes.keys.toArray ++ visible.tables.keys.toArray ++
    (earlier false).filter fun n => !visible.codes.contains n && !visible.tables.contains n

/-- A quoted component contributes its letters. Keep each open slot's
    spelling so repeated slots still choose the same name. -/
private def renderedPattern (text : String) :=
  if !text.contains '`' then text
  else if !text.contains '{' then (Frame.Logical.renderedName (Site.token default text)).text
  else "}".intercalate <| (text.splitOn "}").map fun part =>
    let literal := part.takeWhile (· != '{')
    literal.replace "`" "" ++ part.drop literal.length

private def screened (pattern : String) (names : Unit → Array String) (test? : Option (String → Bool)) :=
  if let some test := test? then
    (if pattern.contains '(' then choices pattern names else names ()).filter test
  else choices pattern names

private def catalogNames (b : Review) (fixed : Frame.Substitution.Bindings) (ref : Fixed)
    (sources : Source.FileExports → Array String := fun v => v.codes.keys.toArray) :=
  let pattern := renderedPattern (bound fixed ref.text)
  let test? := if b.interval?.isNone || !pattern.contains '{' then none else b.interval?.bind (slotFilter? pattern)
  let names := screened pattern (fun _ => sources (b.names ref.site.1)) test?
  if ref.siblings.isEmpty then names else names.filter (!ref.siblings.contains ·)

/-- An operand can select several caller catalogs whose names also
    occur in the fragment's own file. Keep both names on the read. -/
private def catalogKey (origin : Origin) (written : String) (ref : Fixed) (catalog : String) :=
  if origin.1 == ref.site.1 then catalog else
  if ref.text.contains '{' then written ++ "=" ++ catalog else written

/-- Different supplying files can spell every member alike. Number the
    files in first-use order across all the headers of an expansion. -/
private def priceName (providers : Std.HashMap String Nat) (origin home : Origin) (term : String) :
    Std.HashMap String Nat × (String → String) :=
  if home.1 == origin.1 then (providers,id) else
  let j := providers.getD home.1 providers.size
  let index := if j == providers.size then providers.insert home.1 j else providers
  let key := Frame.Family.unbraced (leadingName term)
  let key := if j == 0 then key else s!"{key}.{j}"
  (index,catalogKey origin key {site := home,text := term})

private def shownPrices (shown : String → String) (prices : Observed) : Observed :=
  prices.map fun (ts,n) =>
    (#[ts[0]!.toSite.token (shown (String.join (ts.toList.map (·.text))))],n)

/-- Type names and catalogs follow the same leading scope. A supplied
    component later in the name keeps its lexical spelling. -/
private def composedName (site : Origin) (args : Captured) (name : String) : Option Fixed := do
  let ref ← catalogName site args name
  if Frame.Family.bracedName name && ref.spelling?.all (·.exact) then
    if ref.spelling?.isNone then return ref
    return ((argument? args name).filter (·.text.front == '`')).getD ref
  let text := bound (nameParts args (literals args)) ref.text
  let literal := !text.contains '{'
  let spelling? := if Frame.Family.bracedName name then ref.spelling? else
    if literal then none else some {whole? := some (ref.site,text)}
  return {ref with text,refs? := none,literal,spelling?}

private def selectedForm? (args : Captured) (key : String)
    (forms : Array String) (possible : String → Bool) : Option String := do
  if forms.contains key then return key
  if key.contains '{' then
    let names := choices (bindLiterals args key) fun _ => forms
    return ← names.find? forms.contains
  guard (possible key)
  if let some arg := args[key]?.join then
    if arg.literal then return ← forms.find? (· == arg.text)
  forms[0]?

private def workerText? (args : Captured) (text : String) : Option String := do
  guard (text.contains '(' || text.contains ':')
  let head := text.takeWhile fun c => c != '(' && c != ':'
  guard (selectedForm? args head #["fn"] args.contains).isSome
  guard (!(argument? args head).any fun a => a.text.contains '[' || a.text.contains '.')
  return "fn _" ++ text.drop head.length

/-- A supplied name component can include either colon of a selector. -/
private def columnParts (args : Captured) : Keys :=
  args.filterMap fun _ arg => arg.bind fun a =>
    a.column?.map Prod.snd <|> if a.text.contains ':' then some a.text else none

private def columnName (site : Origin) (text : String) := Id.run do
  if text.front != '(' then return text
  let tokens := codeTokens site text
  let .ok (e,_) := Pass.finish (Vive.Surface.expression <* expect "<eof>") {path := site.1,tokens} | return text
  let (base,suffix) := match e with | .index base .. => (base,"[]") | _ => (e,"")
  let some (root,field?) := Frame.tableBase? base | return text
  return root.text ++ field?.elim "" ("." ++ ·) ++ suffix

/-- Only a separator outside the residual holes selects an indexed
    column. The catalog and column may each contain a qualified read. -/
private def indexedMember? (word : String) : Option (String × String) := Id.run do
  if !word.contains '{' then return Source.memberParts? word
  unless Vive.Text.hasPair word ':' do return none
  let mut split? := none
  let mut depth := 0
  let mut i := 0
  for c in word.toList do
    if c == '{' then depth := depth+1
    else if c == '}' then depth := depth-1
    else if depth == 0 && c == ':' && word.get ⟨i+1⟩ == ':' then
      if split?.isSome then return none
      split? := some i
    i := i+c.utf8Size
  return split?.map fun j => (word.extract 0 ⟨j⟩,word.extract ⟨j+2⟩ word.endPos)

private def indexedWord (path : String) (ref : Fixed) (parts : Thunk Keys) : MemberName :=
  let (site,text) := ref.column?.elim (ref.site,ref.text) fun (site,word) =>
    (site,word ++ path.drop (leadingName path).length)
  (site,columnName site (if text.contains '{' then bound parts.get text else text))

/-- Rejoin quoted pieces after row substitution. A whole quoted
    name keeps its protection. -/
private def rejoinedTokens (text : String) (ts : Array Token) (spelled := false) :=
  if !text.contains '`' then Frame.rowTemplate ts else
  let marked := ts.map fun t => if t.text.front == '`' then {t with role := .composed []} else t
  let joined := Frame.rowTemplate marked
  if spelled then joined else joined.map Frame.Logical.renderedName

/-- An open syntax operand can supply the qualifier after a catalog
    or the field separator after a member. Keep its complete receiver. -/
private def qualifierTargets (text : String) (inputs : Keys) (catalog : String → Bool)
    (standalone := false) : List (String × String) := Id.run do
  let ts := rejoinedTokens text (codeTokens ("",1) text) true
  let name := fun (k : String) => k.contains '{' || Identifier.valid (Source.memberName k) true
  let mut words := []
  for i in [:ts.size] do
    let word := issuedPieces ts[i]!.text inputs.contains (fun _ => false)
    -- Inside a joined statement identifier a component cannot emit punctuation.
    let keys := if (input? inputs word).isSome then #[word]
      else if standalone then #[] else (holeNames word).map marker
    for key in keys do
      let some role := input? inputs key | continue
      let [left,_] := word.splitOn key | continue
      let head := if left.isEmpty && i > 0 then ts[i-1]!.text else left
      let book := if standalone then issuedPieces head inputs.contains (fun _ => false) else head
      let start := if left.isEmpty then i-1 else i
      let target := if start ≥ 2 && ts[start-1]!.text == "::" then
        ts[start-2]!.text ++ "::" ++ book else book
      if name book && catalog target then words := (role,target) :: words
  return words.eraseDups

private def statementTargets (f : Frame.DeclarationFamily) (b : Review) (inputs : Thunk Keys)
    (text : String) : List (String × String) :=
  if !f.statements || inputs.get.isEmpty then [] else
  let catalog := fun key =>
    (indexedMember? key).isNone &&
      (key.contains '{' || (input? inputs.get key).isSome || (b.names f.file).codes.contains (Source.memberName key))
  qualifierTargets text inputs.get catalog (standalone := true)

private def staticSlot (inputs : Captured) (word : String) :=
  let name := slotName inputs word
  if inputs.contains name then marker name else name

/-- Keep a leading quoted input distinct from a literal prefix until
    the selector has found its capturing declaration. -/
private def Review.selectorTokens (b : Review) (inputs : Thunk Captured) (text : String) (ts : Array Token) :=
  if !text.contains '`' then Frame.rowTemplate ts else
  (rejoinedTokens text ts true).map fun t =>
    if t.text.front == '`' && (b.staticOrigin? (slotName inputs.get t.text)).isSome then t
    else Frame.Logical.renderedName t

/-- A computed suffix can leave only its number in the issued
    default. The written operand still identifies its static prefix. -/
private def Review.computedPrefix (b : Review) (site : Origin) (inputs : Thunk Captured) (text : String) : Bool := Id.run do
  unless text.contains '{' && Vive.Text.hasPair text ':' && b.hasStaticInput do return false
  let ts := b.selectorTokens inputs text (codeTokens site text)
  for i in [1:ts.size] do
    if Frame.Logical.CodeScope.Formula.opener ts i &&
        (b.staticOrigin? (staticSlot inputs.get ts[i-1]!.text)).isSome then return true
  return false

/-- Arithmetic reads retain each operand's supplier even when the
    result appends to a name in a different module. -/
private def operandBooks (b : Review) (site : Origin) (args : Captured) (ts : Array Token) : Frame.Codes :=
  let codes := b.books site.1
  let lexical := args.fold (init := true) fun same _ a =>
    same && a.all fun ref => ref.site.1 == site.1 && ref.spelling?.isNone
  if lexical then codes else
  let words := Core.deferredIndex fun _ =>
    ts.foldl (init := ({} : Std.HashMap (Nat × Nat) String)) fun words t =>
      words.insertIfNew (t.toSite.sourceLine,t.toSite.sourceColumn) t.text
  let definition := fun (source : Site) => do
    let word ← words.get[(source.sourceLine,source.sourceColumn)]?
    let arg ← catalogName site args word
    guard (arg.site.1 != site.1)
    return b.names arg.site.1
  {codes with definition? := fun t => definition t <|> codes.definition? t}

/-- Each type root in a supplied array or application keeps its own
    scope even if a later helper refers to the whole type by name. -/
private def fixedArgument (b : Review) (site : Origin) (args : Captured)
    (closed : Bool) (word : String) (reads? : Option Observed := none)
    (isLocal : String → Bool := fun _ => false) (defaultKey? : Option String := none) : Option Fixed :=
  let word := if word.contains '{' && word.contains '(' then
      let original := Frame.rowTemplate (codeTokens site word)
      -- A fixed catalog member can supply a number even when its
      -- spelling is open. A public input can override its default.
      let values := b.supplied.fold (init := literals args) fun keys k link =>
        if link.argument then keys else
        let number? := args[k]?.join.filter (fun a => a.text.toNat?.isSome)
        number?.elim keys fun a => keys.insert k a.text
      let assigned := (b.initializerChoices?.bind (·.get.types[word]?)).any (fun xs =>
        let pattern := amountPattern word
        xs.any fun a => a.refs.any fun (file,name) => file == site.1 && amountPattern name == pattern)
      let tokens := computedNames (operandBooks b site args original) (formulaSlots args values assigned) args.contains original
      if original.size == tokens.size then word else
        Frame.DeclarationFamily.tokenText {path := site.1,tokens} (tokens.size-1)
    else word
  let word := slotName args word
  let slots := closed && word.contains '{'
  -- An exact slot passes its name and scope through every helper.
  -- A quoted literal in a longer name can still use the column.
  -- Forward a selected open cell intact. It belongs to the
  -- instantiation and can recur inside several operands.
  let issued? := (input? args word).join.filter fun a => a.emitted && a.literal && a.text.front == '{'
  let issued? := issued? <|> if defaultKey?.isNone || word.front == '{' || !word.contains '{' then none else do
    let cells ← (holeNames word).toList.mapM fun k => (input? args (marker k)).join
    guard (cells.any (·.emitted) && cells.all (·.literal))
    let ts := codeTokens site word
    guard (Frame.Template.starts ts 0 && (Frame.Template.gather ts 0 "").1+1 == ts.size)
    let text := bound (literals args) word
    return ({site,text,literal := true} : Fixed)
  let copied? := issued? <|> if !slots then none else
    let input := (args[word]?.join) <|> (argument? args word).filter (·.text.front == '`')
    input.filter fun a =>
      a.spelling?.any (·.whole?.isSome) || a.text.front == '`' && a.privateColumn?.isSome
  if let some a := copied? then
    some ({a with spelling? := a.spelling?.map fun h => ({h with exact := true} : Spelling)} : Fixed)
  else
  let usesScopes := slots && hasSpelling args
  if usesScopes && word.back != ')' && ((lex site.1 word 1).toOption.map Frame.rowTemplate).any (fun ts =>
      ts[(Frame.Logical.signatureAt ts 0).2]?.any (·.endColumn == word.length + 1)) then
    composedName site args word else
  let fixed := if slots then literals args else {}
  let key := bound fixed word
  -- In Box<{lib}.Item>[Count::N], the item type and the size can
  -- come from different files. Keep the type's scope as we fold sizes.
  let annotation := word.front == ':' && word != ":="
  let ty := if annotation then word.drop 1 else word
  -- A list binds its names and interpolations together in selectedCells.
  let value := if key == word || word.front == '[' then
    let text := match reads? with
      | none => codeValues b site (.pure args) ty
      | some values => codeValuesAt ty values
    fixedName site args text
  else
    (fixedName site args ty).map fun a =>
      let refs? := a.refs?.map (·.map fun (file,ty) => (file,bound fixed ty))
      {a with text := codeValues b a.site (.pure args) (bound fixed a.text),refs?}
  let value := if usesScopes && compoundType ty then value.map fun a =>
      let refs := boundTypes args ty fun n =>
        if n.contains '{' then composedName site args n else fixedName site args n
      {a with refs? := some refs} else value
  let value := if annotation then
    value.map fun a => {a with text := ":" ++ a.text,refs? := some a.refs}
    else value
  let value := if !word.contains ':' && !word.contains '{' || word.back == ')' then value else
    match catalogName site args word with
    | none => value
    | some ref =>
      let (home,term) := indexedWord word ref (Thunk.mk fun _ => columnParts args)
      let term := if term.contains '{' && !term.contains ':' then
        let text := bound (args.filterMap fun _ v => v.map (·.text)) term
        let key := Source.labelPath (text.takeWhile (· != '['))
        if key.endsWith ".rows" then text else term
        else term
      if !term.contains ':' && (term.back != ']' || term.contains '{') then value else
      let text := bound fixed term
      value.map fun a =>
        if a.site == home && a.text == text then a else {a with column? := some (home,text)}
  let value := match workerText? args word with
    | none => value
    | some text =>
      let earlier := args.toList.map fun (key,arg) => (key,arg.map (·.toBinding))
      let arg := value.getD {site,text := word}
      some {arg with worker? := some {site,text,earlier,defaultKey?}}
  let root := (leadingName (columnName site word)).takeWhile (· != '[')
  let place? := if isLocal root then some root else (argument? args root).bind (·.place?)
  let value := if place?.isSome then value.map fun a => {a with place?} else value
  if !closed || args.contains key then value else
  -- A syntax suffix such as 4K retains its spelling. For a numeric
  -- input the issuing module may already have resolved a code member.
  -- A syntax operand can end an expression before a later suffix.
  let fixedSyntax := fun (_ : Unit) => b.callPath?.any fun path =>
    path.root.parameters.all (·.input.captured)
  let openInput := fun (t : Token) => (input? args t.text).any fun a => !a.any (·.literal)
  let amount := if key.contains ':' && !key.contains '{' && fixedSyntax () &&
      (args.isEmpty || !(codeTokens site key).any openInput) then value.elim key (·.text) else key
  if Identifier.valid (Source.labelName key) true || (number.value? amount).isSome ||
      (key.front.isDigit && key.toSubstring.all Frame.Template.nameChar && fixedSyntax ()) ||
      fixedList args key then
    value.map fun a => {a with literal := true}
  else if key.front == '(' then
    match Frame.Dimension.evaluate {} (codeTokens site amount).pop with
    | .ok (_,text) => value.map fun a => {a with text,literal := true}
    | _ => value
  else value

/-- A live input keeps its lexical name in a type or catalog selector. -/
private def lexicalInputs (f : Frame.DeclarationFamily) (loops : List Frame.Family)
    (known : Thunk Captured) : Thunk Captured × (String → Bool) :=
  let site := f.definitionId
  let live := fun (p : Frame.TemplateFormal) =>
    (p.input matches .capture .place | .capture (.value _)) && !loops.any (·.names.contains p.key)
  let types := Thunk.mk fun _ => f.parameters.foldl (init := known.get) fun args p =>
    if !live p || !args.contains p.key then args else
    let name := Frame.Family.roleKey p.key
    let lexical : Fixed := {site,text := name,literal := true,place? := some name}
    if loops.isEmpty || p.key.front == '{' then args.insert p.key (some lexical) else
    -- An open column can own a hole while the bare name stays lexical.
    let args := args.insert p.key (some {lexical with literal := false})
    let args := args.insertIfNew (marker p.key) (some lexical)
    if args.contains name then args else args.insertIfNew (marker name) (some lexical)
  let liveName := fun name => f.parameters.any (fun p => p.key == name && live p)
  (types,liveName)

/-- An operand or a syntax default can use a live name anywhere
    within a type. A bare unrelated name needs no substitutions. -/
private def syntaxBindings (known : Captured) (names : Thunk Captured) (text : String) :=
  if known.isEmpty || Identifier.valid text true && !known.contains text then known else names.get

private def Fixed.writtenMember (a : Fixed) := a.column?.getD (a.site,a.text)

/-- The value of an omitted member can already be a number. Reading
    or forwarding one of its fields still needs the original member. -/
private def memberField? (args : Captured) (word : String) : Option Fixed := do
  let (key,field) ← Identifier.qualified word
  let a ← argument? args key
  let (site,name) := a.writtenMember
  let _ ← Source.memberParts? name
  let bind := bindLiterals args
  let field := if !field.contains '`' then bind field else
    mapJoinedNames field (fun _ k =>
      if k.front != '`' || !args.contains k then bind k else
      ((argument? args k).filter (·.literal)).elim (marker k) (·.text)) bind
  return {a with site,text := name ++ "." ++ field,column? := none}

private def fixedInputs (f : Frame.DeclarationFamily) (b : Review)
    (passed : Captured) (closed := false) (slots : Captured := {}) (projected := false) : Captured :=
  f.parameters.foldl (init := if projected then slots else {}) fun earlier p =>
    let value := passed[p.key]?.getD <| p.default?.bind fun text =>
      -- A syntax default can copy a name. A list keeps its holes open
      -- for the column in scope when the helper reads the list.
      let earlier := if slots.isEmpty || p.input.captured || text.front == '[' || !text.contains '{' then earlier else
        slots.fold (init := earlier) fun args k v =>
          if (input? args k).isSome then args else args.insert k v
      let args := if p.input.captured then earlier else syntaxBindings earlier (lexicalInputs f [] (.pure earlier)).1 text
      if !p.input.captured && (rangeKey? args text).isSome then some {site := f.definitionId,text := ".."}
      else
        let member? := if projected && !p.input.captured then memberField? args text else none
        member? <|> fixedArgument b f.definitionId args closed text (defaultKey? := some p.key)
    let issued? := if (p.input matches .capture .constant) && (value.isNone || !closed && !passed.contains p.key) then
      (b.staticOrigin? (marker p.key)).map fun _ =>
        {site := f.definitionId,text := marker p.key,openWord := true}
      else none
    earlier.insert p.key (issued? <|> value)

private def indexedType? (tables : Frame.TableScope) (symbols : Source.Symbols) (codes : Frame.Codes)
    (site : Token) (catalog field : String) : Option Frame.TableRead :=
  (tables.readColumn (some symbols) codes {site with text := catalog} field).toOption

private def IndexedRead.column (home name : String) (item : Frame.TableRead) : IndexedRead :=
  {name,ty := item.valueType,target? := some (home,item.target.text)}

/-- Keep each written slot. A completed operand may also select a
    column from another module or a different row of the same worker. -/
private def supplementColumns (written extra : List IndexedRead) :=
  if written.isEmpty then extra else if extra.isEmpty then written else
  let key? := fun (r : IndexedRead) => r.target?.map fun target => (target,r.member?,r.ty)
  -- A duplicate display name exposes only the last assignment.
  let slots := written.filterMap fun r =>
    if r.traversal?.isSome then none else some (r.name,key? r)
  let shown := Std.HashSet.ofList ((Std.HashMap.ofList slots).values.filterMap id)
  written ++ extra.filter fun r => !(key? r).any shown.contains

/-- Adding a flat table under the same qualified name must leave the
    existing offset requirement intact. -/
private def reportIndexes (row : Json) (reads : List IndexedRead) : Json :=
  let (rows,columns) := reads.partition (·.traversal?.isSome)
  let add := fun (row : Json) key (items : List IndexedRead) =>
    if items.isEmpty then row else row.setObjVal! key (Json.mkObj (items.map fun r => (r.name,toJson r.ty)))
  add (add row "rowTypes" rows) "columnTypes" columns

private def indexedChoices (tables : Frame.TableScope) (symbols : Source.Symbols) (codes : Frame.Codes)
    (home catalog name key : String) (site : Token) (select : String → Bool) : List IndexedRead :=
  let fields := choices key fun _ => Id.run do
    let group := (codes.group? catalog).bind fun g => g.columns.get.val.toOption
    let fields := (group.getD #[]).map (·.field)
    let some owner := symbols[catalog]? | return fields
    let stem := owner ++ "."
    return fields ++ tables.workers.keys.toArray.filterMap fun id =>
      if id.startsWith stem then some (id.drop stem.length) else none
  fields.toList.filterMap fun field =>
    if !select (catalog ++ "::" ++ field) then none else
    (indexedType? tables symbols codes site catalog field).map (IndexedRead.column home (name ++ "::" ++ field))

private inductive SelectorUse where
  | operand (read? : Option (String → Observed))
  | body (supplied : Bool)
  | input
  | initializer (sites : Array Frame.RowOrigin) (written : Array Token)
      (captured : String → Bool := fun _ => false)
  | offer (suffix : Bool)

private def indexedAt (ts : Array Token) (first stop : Nat) : Bool :=
  match ts[stop]?.map (·.text), first with
  | some "[", _ => true
  | some ")", i+1 => ts[i]!.text == "(" && indexedAt ts i (stop+1)
  | _, _ => false

/-- The first and zipped sources can require offsets. Keep their
    positions separate from scalar bounds and computed indexes. -/
private def rowHeads (args : Captured) (ts : Array Token) : Array (Nat × Nat) := Id.run do
  unless (selectedForm? args ts[0]!.text #["for"] args.contains).isSome do return #[]
  let in_ := ts.findIdx? (·.text == "in") <|> (List.range ts.size).find? fun i =>
    i > 1 && (selectedForm? args ts[i]!.text #["in"] args.contains).isSome
  let tokens := ts.mapIdx fun i t =>
    if i == 0 then {t with text := "for"}
    else if some i == in_ then {t with text := "in"}
    else
      let form := (argument? args t.text).elim "" (·.text)
      if form matches "over" | ".." then {t with text := form}
      else if t.text.contains '{' then {t with text := "arg"} else t
  let .ok (h,_) := Pass.finish Frame.Logical.traversalHead {path := "",tokens} | return #[]
  unless h.extent matches .whole | .over .. do return #[]
  return (#[h.source] ++ h.companions.map Prod.snd).filterMap fun src =>
    let base := match src with | .index base .. => base | _ => src
    (base.members id).1.bareName?.map fun t => (t.line,t.column)

/-- The leading token of an inserted reference belongs to the input at
    that replacement site. This applies to forwarded and local terms. -/
private def issuedSlot (row : Frame.ExpandedRow) (source : String) (token : Token)
    (literal : α) (issued : String → α) :=
  row.origin.lookup (token.column-1) literal fun start width _ =>
    issued ((source.drop start).take width)

/-- An argument can finish one lexical selector and start a second at
    its own site. Replay the replacement offsets for each emitted root. -/
private def issuedOperand (b : Review) (origin : Origin) (args : Thunk Captured)
    (ts : Array Token) : Observed := Id.run do
  let spelling := fun k (a : Fixed) =>
    let raw := (input? b.supplied k).filter fun link => !link.reads.isEmpty
    -- A complete arithmetic operand acquired its members at their
    -- issuing sites. Its first column does not own the other terms.
    if (raw.bind Link.amount?).any (·.length > 1) then
      (a.site,a.text)
    else a.column?.getD (a.site,raw.elim a.text (·.text))
  let composed := fun k => (argument? args.get k).any fun a =>
    let word := (spelling k a).2
    !Identifier.valid word && word.toNat?.isNone
  unless ts.any (fun t => composed t.text || (holeNames t.text).any (composed ∘ marker)) do return []
  let text := Frame.DeclarationFamily.tokenText {path := origin.1,tokens := ts} ts.size
  let values := args.get.filterMap fun k arg => arg.map fun a => (spelling k a).2
  let row := Frame.Substitution.scan text values 0 0 ⟨"",{number := origin.2}⟩
  let at? := fun (t : Token) =>
    let literal := (t.text,({site := origin,text := t.text} : Fixed))
    issuedSlot row text t (some literal) fun root =>
      (argument? args.get root).map fun a =>
        (root ++ "=" ++ t.text,{a with site := (spelling root a).1,text := t.text})
  -- The row that formed a still-open suffix owns its inputs.
  -- Retain the suffix as one token when reading the surrounding terms.
  let ts := rejoinedTokens row.text (codeTokens origin row.text)
  let ts := if !row.text.contains '{' then ts else computedSuffixes ts fun i stop =>
    some (String.join ((ts.extract (i-1) (stop+1)).toList.map (·.text)))
  return scalarReads b origin at? ts

private def maskApplication (text : String) :=
  text.contains '(' && text.contains 'm' && (text.splitOn "maskof").length > 1

private def selectsCode (text : String) (explicit := false) :=
  (if explicit then Vive.Text.hasPair text ':' else text.contains ':' || text.contains '.') || maskApplication text

/-- Reuse the operand binder's boundaries. A mask member belongs to
    the leading catalog, but its condition keeps the enclosing scope. -/
private def maskMembers (ts : Array Token) (start : Nat)
    (members : Std.HashMap Nat (Nat × String)) : Std.HashMap Nat (Nat × String) := Id.run do
  let head := fun (start : Nat) => Id.run do
    for j in [start:ts.size] do
      if ts[j]!.text != "(" then return j
    return start
  let i := head start
  let (book,_) := Frame.Logical.signatureAt ts i
  let size := members.size
  let mut first := start
  let mut entries := members
  for _ in [start:ts.size] do
    let stop := Frame.DeclarationFamily.endAt false {path := "",tokens := ts,pos := first}
    if stop == first then break
    if first != start then entries := entries.insert (head first) (i,book.text)
    -- Interpolations occupy a name slot at their authored width. Only
    -- the original tokens supply the catalog, keys and conditions.
    if first+1 < stop then
      let cells := (ts.extract first stop).map fun t =>
        if t.text.contains '{' then {t with text := "slot"} else t
      if let .packed cuts := (Frame.Logical.Arguments.beginning .arguments cells 0).head then
        for k in cuts do entries := entries.insert (first+k) (i,book.text)
    unless ts[stop]?.any (·.text == ",") do break
    first := stop+1
  -- Without a member, the family position selects all assigned bits.
  return if entries.size == size then entries.insert i (i,book.text) else entries

private def declaredFields (group : Frame.CodeGroup) (includeIndexed : Bool) : Array String :=
  (group.columns.get.val.toOption.getD #[]).filterMap fun c =>
    if includeIndexed || (c.encoding matches .unsigned _) then some (if c.field == "mask" then "`mask`" else c.field)
    else none

/-- A whole member operand can carry its own field. A written field
    instead binds the operand to a label, also at its repeated uses. -/
private def memberWords (group : Frame.CodeGroup) (whole : Bool) : Array String :=
  let labels := group.members.map Prod.fst
  if !whole then labels else
  let masks := group.members.filterMap fun (k,n) =>
    (Frame.CodeGroup.bit group.family k n).toOption.map fun _ => k ++ ".mask"
  labels ++ masks ++ ((declaredFields group false).flatMap fun col =>
    labels.map fun k => k ++ "." ++ col)

private def resolvedSelections (b : Review) (origin : Origin) (fixed : Keys) (args : Thunk Captured)
    (labels? : Option (String → Option SlotRule)) (joint : Bool)
    (ts : Array Token) (use : SelectorUse) (hidden? : Option (Token → Bool))
    (amounts : List (Nat × Array Token)) (prices : Observed) (openSuffix := false) :
    Observed × List IndexedRead := Id.run do
  let suffixes := openSuffix || use matches .offer true
  let input := use matches .input | .initializer .. | .offer _
  let caller := !(use matches .operand _)
  let mut out := prices
  let mut columns := []
  let parts := args.map (nameParts · fixed)
  let slots := args.map markers
  let named := !(use matches .body false | .operand _)
  let suppliedColumns := if named then args.map columnParts else .pure {}
  let heads := Thunk.mk fun _ => rowHeads args.get ts
  let traversal := fun (i : Nat) => suffixes || heads.get.contains (ts[i]!.line,ts[i]!.column)
  let rowName := fun suffix => (selectedForm? args.get suffix #["rows"] (fun _ => false)).isSome
  let member := fun (name : String) =>
    if !name.contains '{' then name else
    let head := name.takeWhile (· != '{')
    renderedPattern (head ++ bound parts.get (name.drop head.length))
  -- Both sets and masks resolve members in the leading catalog's scope.
  let mut subset? : Option (Nat × String) := none
  let mut masks : Std.HashMap Nat (Nat × String) := {}
  let mut first := 0
  for j in [:ts.size] do
    if j < first || j > 0 && [".","::"].contains ts[j-1]!.text then continue
    if subset?.isSome then
      if ts[j]!.text == "]" then
        subset? := none
        continue
      if ts[j]!.text == "," then continue
    if ts[j]!.text == "maskof" && ts[j+1]?.any (·.text == "(") && j+2 < ts.size then
      masks := maskMembers ts (j+2) masks
    let mask? := if masks.isEmpty then none else masks[j]?
    let set? := subset? <|> mask?
    let i := set?.elim j Prod.fst
    let root := ts[i]!.text
    let (name,label?,end_) := match set? with
      | some (_,family) => (family,some (if j == i then "*" else Source.labelName ts[j]!.text),j+1)
      | none => selectorAt ts i
    if label? == some "[" then
      first := end_
      subset? := some (i,name)
      continue
    -- Either neighbor can supply the second colon.
    let (name,end_) := if named && label?.isNone && ts[end_]?.any (·.text == ":") &&
        (name.back == '}' || ts[end_+1]!.text.front == '{') then
      (name ++ ":" ++ ts[end_+1]!.text,end_+2) else (name,end_)
    let last := label?.getD name
    -- The opener can have come from a separate syntax input even
    -- after an initializer has substituted its default spelling.
    let tail? : Option String := ts[end_]?.bind fun t => do
      guard set?.isNone
      if t.text == "." || t.text == "[" then
        let .initializer sites .. := use | none
        guard label?.isSome
        let row ← sites[t.sourceLine-1]?
        return ← ((row.token t.sourceColumn).uses row).findSome? fun (site,role) => do
          let .supplied key := role | none
          let slot := marker key
          guard (site == origin && b.syntaxInput slot)
          return slot
      let word := if Frame.Template.hole ts end_ then marker ts[end_+1]!.text else t.text
      guard (Frame.Family.bracedName word || Identifier.valid word || word.front == '`')
      guard (label?.isSome || named && (argument? args.get (writtenRoot root name)).any Fixed.memberInput)
      let slot := if word.front == '{' then (input? slots.get word).getD word else marker word
      guard (b.syntaxInput slot)
      return slot
    let bracket := indexedAt ts i end_
    let whole? := if bracket || !named || i < 2 && last.back != '}' && !input then none else
      let input := if last.back != '}' then last else
        "{" ++ (last.toSubstring.takeRightWhile (· != '{')).toString
      (argument? args.get input).filter Fixed.indexed
    let indexed := bracket || openSuffix || (use matches .offer _) || caller && tail?.isSome ||
      whole?.isSome && (input || last.back == '}' || traversal i)
    unless label?.isSome || caller && indexed do
      if let .operand (some read) := use then out := read root ++ out
      continue
    if hidden?.any (fun hide => hide ts[i]!) then
      if set?.isNone then
        let .initializer sites .. := use | continue
        let some next := ts[end_]? | continue
        let some row := sites[next.sourceLine-1]? | continue
        unless (next.text == "." || next.text == "[") && (row.token next.sourceColumn matches .bound ..) do continue
      else if let .initializer sites .. := use then
        let t := ts[j]!
        if t.sourceLine == t.line && (Frame.assemblyAt? sites t.toSite).isNone && sites[t.sourceLine-1]?.all
            (fun row => row.token t.sourceColumn matches .literal) then continue
    let path := writtenRoot root name
    let row? := if label?.isSome then none else (Identifier.qualified path).filter fun (_,suffix) =>
      rowName suffix && traversal i
    let family := row?.elim path Prod.fst
    let label := label?.getD (row?.elim "" Prod.snd)
    -- A forwarded operand can end at the dot. Only its receiving
    -- expression has the field, so this prefix grants no ordinal.
    let some (field,stop) := (if mask?.isSome then some ("mask",end_)
      else if ts[end_]?.any (·.text == ".") then
      ts[end_+1]?.map fun t =>
        let field := if let .initializer sites .. := use then
          let slot := marker t.text
          if t.text.front == '`' && b.syntaxInput slot && sites[t.sourceLine-1]?.any (fun row =>
              match row.token t.sourceColumn with
              | .bound key _ 0 => key == marker (Source.labelName t.text)
              | _ => false) then slot else t.text
          else t.text
        (field,end_+2)
      else some (tail?.elim ("",end_) fun slot => (slot,end_+1))) | continue
    let target? : Option Fixed := match use with
      | .initializer sites _ captured =>
        -- residualWords numbers the open static slots. Their first
        -- token retains the capturing module through defaults.
        let slot := Frame.Family.unbraced (leadingName family)
        if family.front == '{' && slot.toNat?.isNone && !captured slot then none else
          some {site := suppliedOrigin origin.1 sites ts[i]!,text := Source.labelPath family}
      | _ =>
        let target? := catalogName origin args.get family
        if target?.any (·.literal) then target? else
        let name := staticSlot args.get family
        let captured? := (b.staticOrigin? name).map fun site =>
          let key := leadingName name
          let pattern := (input? b.supplied key).elim name fun link =>
            if link.text.front == '{' && !Frame.Family.bracedName link.text then
              link.text ++ name.drop key.length else name
          {site,text := Source.labelPath pattern : Fixed}
        captured? <|> target?
    let some target := target? | continue
    let alias? := if !indexed || !named || label?.isSome || row?.isSome then none else
      let (site,term) := indexedWord family target suppliedColumns
      let word := if term.back == ']' then term.takeWhile (· != '[') else term
      match indexedMember? word with
      | some (book,key) => some ({target with site,text := Source.labelPath book},some key,key)
      | none =>
        let value := if word.contains '{' then
          let slots := args.get.filterMap fun _ v => v.map (·.text)
          (bound slots word).takeWhile (· != '[') else word
        let value := Source.labelPath value
        let row? := (Identifier.qualified value).filter fun (_,key) => rowName key && traversal i
        if let some (book,_) := row? then some ({target with site,text := book},none,"rows")
        else if word == term && target.text.front != '(' then none
        else some ({target with site,text := Source.labelPath word},none,"")
    let (target,label?,label) := alias?.getD (target,label?,label)
    let suffix := suffixes && !bracket && whole?.isNone &&
      (!(ts[0]?.any (·.text == "(")) || ts[end_]?.all fun t => [",",")","<eof>"].contains t.text)
    let bare := suffix && label?.isNone && label.isEmpty
    let cell := suffix && label?.isSome && field.isEmpty
    if suffixes && !(bare || cell || label?.isNone && !label.isEmpty) then continue
    let membership := set?.isSome || label == "*" && field.isEmpty
    let supplied := alias?.isSome || input || named && row?.isSome || !caller && membership ||
      caller && (argument? args.get (leadingName family)).isSome
    unless supplied || family.contains '{' || target.text.contains '{' || label.contains '{' || field.contains '{' do
      unless amounts.any (fun (j,_) => i ≤ j && j < stop) do continue
    if (use matches .body _) && label?.isSome && (label.contains '{' || field.contains '{') then
      out := issuedOperand b origin args (ts.extract i stop) ++ out
    let codes := b.books target.site.1
    let keys := if target.text.contains '{' then parts.get else fixed
    let key := if bare then "{member}" else Source.labelName (member label)
    let attr := if bare || cell then "{field}" else tail?.getD (member field)
    -- Other requirements can choose different names from this
    -- header. Their unassigned holes are not open member inputs.
    if !b.pending.isEmpty then
      if b.unassigned key || b.unassigned attr || b.unassigned (bound keys target.text) then continue
    -- An issued tuple with caller-selected column names can leave
    -- both local slots unresolved. Neither is an independent input.
    -- Read their paired alternatives from the column projection.
    if let .initializer _ _ captured := use then
      if target.text.contains '{' && key.contains '{' then
        if let some path := b.callPath? then
          let local_ := fun text =>
            let slots := holeNames text
            !slots.isEmpty && slots.all fun k =>
              !captured k && !k.startsWith Frame.privateStem && (input? b.supplied k).isNone &&
                !path.root.parameters.any (fun p => Frame.Family.roleKey p.key == Frame.Family.roleKey k)
          if !path.closed && local_ target.text && local_ key then continue
    -- A rendered hole can hide the quotation on the caller's column.
    let openKey := set?.isNone && label?.isSome && (b.syntaxInput key ||
      field.isEmpty && Frame.Family.bracedName key &&
      ((b.issuedBindings? origin).bind (input? · key)).any b.syntaxInput)
    -- A whole syntax operand can end in another selector. A
    -- column name varies the label and keeps the written field.
    let openRead := openKey && (indexed || field.isEmpty || field.contains '{' || attr.contains '{' ||
      (input? b.supplied label).all Link.argument &&
        -- Initializer slots already name the issuing input.
        !b.columnNames.get.contains (if use matches .initializer .. then key else
          (input? b.supplied key).elim key fun v => marker v.text))
    if indexed && !caller && !openKey then continue
    let sources (visible : Source.FileExports) :=
      let codes := visible.codes.keys.toArray
      if label?.isNone && !bare then visible.tables.keys.toArray else if !indexed then
        if caller && (openKey || !attr.isEmpty) then codes ++ visible.tables.keys.toArray else codes
      else
        let products := visible.nominals.keys.filter fun n => !visible.codes.contains n
        codes ++ visible.tables.keys.toArray ++ products.toArray
    -- A bound syntax member can include the field. A bare member
    -- keeps its literal spelling even if an input has the same name.
    let (key,attr) := if openKey || !attr.isEmpty then (key,attr) else
      let word := if Frame.Family.bracedName key then (argument? args.get key).elim key (·.text) else key
      let column? := (Identifier.qualified word).map fun (k,a) => (Source.labelName k.trim,a.trim)
      (column?.filter fun (k,a) => (k == "*" || Identifier.valid k true) &&
        Identifier.valid (Source.labelName a) true).getD (key,attr)
    let interval? : Option (String → String → Bool) := do
      let rule ← b.interval?
      guard (key.contains '{')
      let pattern := renderedPattern (bound keys target.text)
      if !pattern.contains '{' then
        let test ← slotFilter? key rule
        return fun _ => test
      let test ← slotFilter? (pattern ++ "::" ++ key) rule
      return fun name =>
        let start := name ++ "::"
        fun label => test (start ++ label)
    let rootRule? := labels?.bind fun rules =>
      slotFilter? (renderedPattern (bound keys target.text)) rules
    let memberRule? := labels?.bind fun rules =>
      if !key.contains '{' then none else
      slotFilter? (renderedPattern (bound keys target.text) ++ "::" ++ key) rules
    for catalog in catalogNames b keys target sources do
      if rootRule?.any (fun test => !test catalog) then continue
      let hidden := (bare || label?.isSome) && b.sibling root catalog
      let home := target.site.1
      let symbols := if b.tableSibling root catalog then {} else (b.names home).tables
      let tables := b.tables home
      let name := match use with
        | .initializer _ expected _ =>
          if origin.1 == home then catalog else
          let expanded := ts.size != expected.size
          -- Captured symbols include private source addresses. Publish the
          -- selected catalog in the same supplying scope.
          let privateWord := family.contains '{' && !(family.splitOn Frame.privateStem).tail.isEmpty
          let written := if privateWord then catalog
            else if expanded then family else expected[i]!.text
          if expanded || family.contains '{' || b.callPath?.any (fun p => !p.closed || p.multiple) then
            -- A middle helper and its caller can supply different
            -- declarations with the same name at the same selector.
            let owner? := b.callPath?.bind fun p =>
              if home == p.root.file then none else p.steps.findIdx? (·.target.1 == home)
            let slot := owner?.elim written fun n => written ++ "[" ++ toString n ++ "]"
            slot ++ "=" ++ catalog
          else written
        | _ => catalogKey origin family target (if alias?.isSome then catalog else writtenRoot root catalog)
      let lexical := fun n => !b.tableSibling root n
      -- A whole syntax member can carry its own index. A generated
      -- code member can also index a column in a same-named table.
      if caller && (!indexed || tail?.isSome) && symbols.contains catalog then
        let read := fun col keep => indexedChoices tables symbols {} home catalog name col ts[i]! keep
        if openKey then columns := read key lexical ++ columns
        else if !attr.isEmpty && !Frame.CodeRead.isProperty (key == "*") attr then
          let col := Source.labelName attr
          let book := if target.text.contains '(' then catalog else renderedPattern (bound keys target.text)
          for issued in b.issuedFields root catalog key col do
            let select := issued.accepts book key col
            let field := if issued.column.contains '{' then col else issued.column
            columns := read field (fun n => lexical n && select n) ++ columns
      if hidden && !indexed then continue
      if label?.isNone then
        if let some item := symbols[catalog]?.bind (tables.worker? ts[i]!) then
          let row := bare || !label.isEmpty
          if (!row || item.kind matches .rows _) && target.place? != some catalog && !b.place root catalog then
            let read : IndexedRead := if !row then {name,ty := item.valueType} else
              let site := whole?.elim origin (·.site)
              {name := name ++ ".rows",ty := item.valueType,traversal? := some ⟨family.back == '}',site,catalog⟩}
            columns := read :: columns
        -- The receiver of a bare catalog can append a member or column.
        unless bare do continue
      if indexed then
        let codes := if hidden then {} else codes
        -- A helper can omit or bind an entire indexed field such as
        -- fee[0] while its catalog remains open.
        let field := if openKey || !Frame.Family.bracedName label then key else
          whole?.elim key fun input =>
            let term := (indexedWord label input suppliedColumns).2
            let col := Source.labelName ((term.takeWhile (· != '[')).trim)
            if Identifier.valid col true then col else key
        columns := indexedChoices tables symbols codes home catalog name field ts[i]! lexical ++ columns
        if hidden || !(bare || cell || tail?.isSome) && alias?.isSome then continue
        -- A syntax operand can finish a member read and supply the
        -- column receiving the index, as in Item.rank+%Buyer::fee.
        if bracket && !openKey && attr.isEmpty then continue
      let some group := codes.group? catalog | continue
      if cell && (group.columns.get.val.toOption.getD #[]).isEmpty then continue
      if openRead || (choices (key ++ "." ++ Source.labelName attr) fun _ => #["*.len"]).contains "*.len" then
        out := (#[ts[i]!.toSite.token (name ++ "::*.len")],Int.ofNat group.members.size) :: out
      if key == "*" && !attr.isEmpty && mask?.isNone then continue
      let all := fun _ : Unit => group.members.map (·.1)
      let members := if key == "*" then all () else screened key all (interval?.map (· catalog))
      let members := memberRule?.elim members fun test =>
        members.filter fun value => test (catalog ++ "::" ++ value)
      -- The unbound part of an emitted catalog name can also supply
      -- the member. Match both before forgetting the catalog's prefix.
      let matched? : Option String := do
        guard (!target.text.contains '(' && target.text.contains '{' && key.contains '{')
        if joint || membership then return key
        -- Two explicit inputs can carry the same static word across
        -- the catalog and member. Retain the supplier and both prefixes.
        let operand ← argument? args.get key
        guard (operand.site.1 == target.site.1 && !operand.text.contains '(')
        let inputs := holeNames target.text
        guard ((holeNames operand.text).any inputs.contains)
        return operand.text
      let members := matched?.elim members fun pattern =>
        let root := renderedPattern (bound keys target.text)
        let start := catalog ++ "::"
        let same := choices (root ++ "::" ++ pattern) fun _ => members.map (start ++ ·)
        same.map (·.drop start.length)
      let declared := fun _ : Unit => declaredFields group caller
      let fields := choices attr fun _ => #["mask"] ++ declared ()
      let fields := if openRead then
          let free := if field.isEmpty then #["","mask"] else #[""]
          fields ++ (free ++ declared ()).filter (!fields.contains ·)
        else fields
      for col in (if bare then fields.push "" else fields) do
        let read? := if col.isEmpty then some Frame.CodeRead.ordinal else Frame.CodeRead.suffix? codes catalog col
        let some read := read? | continue
        let suffix := if col.isEmpty then "" else "." ++ col
        if let .column c := read then
          if b.tableSibling root (catalog ++ "::" ++ c.field) then continue
        let cell? := if !caller then none else match read with
          | .column c => (indexedType? tables symbols codes ts[i]! catalog c.field).filter (·.valueType != "word")
          | _ => none
        -- An index after Item.data selects a byte within that member.
        if bracket && !openKey && !cell?.any (·.valueType == "bytes") then continue
        for key in members do
          let label := name ++ "::" ++ key ++ suffix
          if let some item := cell? then
            if (group.value catalog key false).isOk then
              columns := {IndexedRead.column home label item with member? := some key} :: columns
            continue
          if let some n := scalar? codes ts[i]! ⟨catalog,key,0,read⟩ then
            out := (#[ts[i]!.toSite.token label],n) :: out
  return (out,columns)

private def Review.quotedInput (b : Review) (k : String) :=
  k.front == '`' && (input? b.supplied k).all (·.kind == .caller) &&
    b.parameters.any (fun p => !p.input.captured && p.key == k)

private def openSelections (b : Review) (origin : Origin) (fixed : Keys) (args : Thunk Captured)
    (ts : Array Token) (use : SelectorUse) (hidden? : Option (Token → Bool) := none)
    (joint := false) (labels? : Option (String → Option SlotRule) := none) :
    Observed × List IndexedRead := Id.run do
  -- An unassigned quoted input can finish a member on the issued row.
  -- Join its original token before turning the input into an open slot.
  let slot := b.quotedInput
  let quoted := fun (t : Token) => slot t.text
  let ts := if (use matches .initializer ..) && ts.any quoted then
    let joined := Frame.rowTemplate <| ts.map fun t => if quoted t then {t with role := .composed []} else t
    joined.map fun t => if !joinedQuote t.text then t else
      {t with text := issuedPieces t.text slot (fun _ => false)}
    else ts
  let read := resolvedSelections b origin fixed args labels?
  unless Frame.Logical.CodeScope.Formula.present ts do return read joint ts use hidden? [] []
  let (terms,amounts) := computedInputs (operandBooks b origin args.get ts) (formulaSlots args.get fixed) args.get.contains ts true
  -- A replaced operand can itself assemble a catalog, label or field.
  -- Resolve it in the supplying scope before reviewing the resulting name.
  let role := match use with
    | .initializer sites _ captured => SelectorUse.initializer sites #[] captured
    | _ => .input
  let prices := amounts.flatMap fun (_,amount) =>
    let issued := if role matches .input then issuedOperand b origin args amount else []
    (read false amount role none [] issued).1
  return read joint terms use hidden? amounts prices

/-- A separator can finish one read and start another. Offer the
    preceding catalog only at the issued input's position. -/
private def qualifiedSelections (b : Review) (family root : Frame.DeclarationFamily)
    (sites : Array Frame.RowOrigin) (ts : Array Token) : Observed × List IndexedRead := Id.run do
  let ts := Frame.rowTemplate ts
  let use := SelectorUse.initializer sites #[]
  let mut prices := []
  let mut fields := []
  let mut seen : Std.HashSet (String × String) := {}
  for i in [:ts.size] do
    let (name,member?,stop) := selectorAt ts i
    let at_ := if member?.isSome then stop-2 else stop
    let some sep := ts[at_]? | continue
    unless sep.text == "::" do continue
    let col := sep.toSite
    let row := sites[col.sourceLine-1]!
    let separator := row.token col.sourceColumn
    let open_ := (separator.operandUses row col.sourceColumn).any (suppliedOperand root)
    let key := ((suppliedOrigin family.file sites ts[i]!).1,name)
    if seen.contains key then continue
    -- An omitted expression can supply a second catalog. Its final
    -- member can still come from a separately replaceable list.
    let label? : Option Token := do
      guard (!open_ && member?.isSome)
      let .bound _ _ offset := separator | none
      guard (offset > 0)
      let t := ts[stop-1]!
      let item := t.toSite
      guard (item.sourceLine != col.sourceLine)
      let origin := sites[item.sourceLine-1]!
      let roles := (origin.token item.sourceColumn).operandUses origin item.sourceColumn
      let slot ← roles.findSome? fun (site,role) => do
        let .selected (some key) := role | none
        guard (site == root.definitionId && root.parameters.any fun p =>
          !p.input.captured && Frame.Family.roleKey p.key == Frame.Family.roleKey key)
        return marker key
      return {t with text := slot}
    unless open_ || label?.isSome do continue
    if open_ then seen := seen.insert key
    let rest := ts.extract i at_
    let terms := label?.elim rest fun t => (rest.push sep).push t
    let (more,types) := resolvedSelections b family.definitionId {} (.pure {}) none false
      terms use none [] [] open_
    prices := more ++ prices
    fields := types ++ fields
  return (prices,fields)

/-- Bare inputs have no braces. Only a name after a member can
    provide its suffix, so avoid reading ordinary literal expressions. -/
private def spacedMember (text : String) (supplied := false) : Bool := Id.run do
  let start := if supplied then 1 else Vive.Text.findPair text ':' + 3
  for i in [start:text.utf8ByteSize] do
    if Lexer.byteAt text i > Lexer.ascii ' ' then continue
    let c := Lexer.byteAt text (i-1)
    if Lexer.letter c || Lexer.digit c || c == Lexer.ascii '`' || c == Lexer.ascii '*' || supplied && c == Lexer.ascii '}' then
      let next := Lexer.byteAt text (Vive.Text.scan text Char.isWhitespace i)
      if Lexer.letter next || next == Lexer.ascii '`' || supplied && next == Lexer.ascii '{' then return true
  return false

/-- A caller can replace a syntax default with another member or field
    of a private family. The fixed rows have already been substituted. -/
private def selectableCodes (b : Review) (origin : Origin) (fixed : Frame.Substitution.Bindings) (cell : Bool) (args : Thunk Captured)
    (text : String) (operand? : Option (String → Observed) := none) : Observed := Id.run do
  let cell := cell && !maskApplication text
  let text := if cell then Frame.CodeProjection.selectedWord text else text
  if cell then
    if let some (_,book,_) := Frame.CodeColumns.operand? text then
      if b.sibling book book then return []
  if text.endsWith "::[]" then
    let some ref := catalogName origin args.get (text.dropRight 4) | return []
    return (catalogNames b fixed ref).toList.filterMap fun name => do
      guard (!b.sibling (text.dropRight 4) name && ((b.books ref.site.1).group? name).isSome)
      let key := catalogKey origin (text.dropRight 4) ref name ++ "::[]"
      return (#[(Site.atPosition origin.2 1).token key],0)
  let qualified := selectsCode text
  let dynamic := operand?.isSome || text.contains '{' || text.contains ':' && (b.hasStaticInput || spacedMember text)
  unless qualified || dynamic || cell do return []
  let tokens := if cell then #[(Site.atPosition origin.2 1).token text] else codeTokens origin text
  let out := if qualified then codeReads b origin args tokens else []
  unless dynamic || cell && out.isEmpty || tokens.any (fun t => t.text == "in" || t.text == "maskof") do return out
  let ts := b.selectorTokens args text (if cell then codeTokens origin text else tokens)
  return (openSelections b origin fixed args ts (.operand operand?) (joint := b.callPath?.any (·.selected))).1 ++ out

private def localRoot (args : Captured) (root : String) :=
  root.front != '{' && !args.contains (root.takeWhile fun c => c != '.' && c != ':')

/-- Preserve a syntax operand as a code read until a row consumes it. -/
private def rowArgument (b : Review) (site : Origin) (args : Captured) (siblings : List String) (word : String) : Option Fixed := do
  let attach := fun root (a : Fixed) =>
    if !siblings.isEmpty && localRoot args root then {a with siblings} else a
  let select := fun book pre post => (catalogName site args book).map fun a =>
    attach book {a with text := bindLiterals args (pre ++ a.text ++ post),literal := false}
  if word.startsWith ".." then
    if let some (book,_,field) := spliceTerm? word then return ← select book ".." ("." ++ field)
  match Frame.CodeColumns.operand? word with
  | some (_,book,key) => return ← select book "" ("::" ++ key)
  | none => return attach word (← memberField? args word <|> fixedArgument b site args true word)

private def suppliedCode (b : Review) (origin : Origin) (known : Thunk Captured) (word : String) : Observed := Id.run do
  let word := if word.contains ':' then (word.toSubstring.takeRightWhile (· != ':')).toString else word
  let some a := argument? known.get word <|> memberField? known.get word | return []
  unless a.text.contains ':' || a.text.contains '.' do return []
  let b := if a.siblings.isEmpty then b else {b with sibling := fun _ name => a.siblings.contains name}
  let reads := selectableCodes b a.site {} true (.pure {}) a.text
  return reads.map fun (ts,n) =>
    (#[ts[0]!.toSite.token (catalogKey origin word a ts[0]!.text)],n)

private def selectableBytes (b : Review) (origin : Origin)
    (fixed : Frame.Substitution.Bindings) (known : Thunk Captured)
    (term : String) : Constants := Id.run do
  let passed? := argument? known.get term <|> memberField? known.get term
  let selected := passed?.elim term (·.text)
  if !b.pending.isEmpty && b.unassigned (bound fixed selected) then return []
  let some (source,label?,field) := spliceTerm? selected | return []
  let some ref := passed?.elim (catalogName origin known.get source)
    (fun p => some {p with text := source}) | return []
  let books := b.books ref.site.1
  let names := catalogNames b fixed ref
  let mut values := []
  for spelling in names do
    let catalog := Source.memberName spelling
    if b.sibling source catalog then continue
    let some group := books.group? catalog | continue
    let shown := catalogKey origin source ref catalog
    let fields := choices (renderedPattern (bound fixed field)) fun _ =>
      (group.columns.get.val.toOption.getD #[]).filterMap fun c =>
        if c.encoding matches .bytes then some c.field else none
    let labels := label?.elim #[""] fun label => choices (renderedPattern (bound fixed label)) fun _ => group.members.map (·.1)
    for name in fields do
      for key in labels do
        let pick := fun book =>
          (if key.isEmpty then ".." ++ book else book ++ "::" ++ key) ++ "." ++ name
        let value := pick catalog
        let .ok encoded := Frame.CodeColumns.projectedPiece books value | continue
        if encoded != value then
          let display := passed?.elim (pick shown) fun p => catalogKey origin term p value
          values := (display,Json.str encoded) :: values
  return values

private def openColumns (known : Captured) (loop : Frame.Family) :=
  loop.names.foldl (fun args name => if name == "_" then args else args.insert name none) known

/-- Keep each row's catalog, member and field together. Different
    rows can contribute the same operands. Preserve first-use order. -/
private def loopRows [BEq α] [Hashable α] (bind : α → Frame.Substitution.Bindings → α)
    (known : Thunk Captured) (loops : List Frame.Family) (term : α) (supplied := bind) : Thunk Captured × Array α := Id.run do
  -- A fixed sequence has one result and needs no row deduplication.
  if loops.all (fun l => l.rows.size == 1 && l.argument?.isNone) then
    let value := loops.foldl (fun t l => bind t (Frame.Substitution.environment l.names l.rows[0]!)) term
    return (known,#[value])
  let mut terms := #[term]
  let mut known := known
  for loop in loops do
    if loop.rows.isEmpty || loop.argument?.isSome then
      known := .pure (openColumns known.get loop)
      if loop.rows.isEmpty then continue
    -- A caller can replace the entire default collection. A bare name
    -- in a default row can also select a private declaration.
    let mut next := if loop.argument?.isSome then terms else #[]
    let mut seen := if next.isEmpty then {} else Std.HashSet.ofList next.toList
    let bind := if loop.argument?.isSome then supplied else bind
    for row in loop.rows do
      let bindings := Frame.Substitution.environment loop.names row
      for item in terms do
        let value := bind item bindings
        if seen.contains value then continue
        seen := seen.insert value
        next := next.push value
    terms := next
  return (known,terms)

/-- A literal row can forward an input. Embedding that row's binder
    in a catalog name must leave the input selectable. -/
private def symbolic (known : Thunk Captured) (text : String) (env : Frame.Substitution.Bindings) :=
  let bindings := if !text.contains '{' then env else env.fold (init := env) fun args name value =>
    if !known.get.contains value || !Frame.Family.inputName value then args else
    args.insert ("{" ++ Frame.Family.unbraced name ++ "}") ("{" ++ value ++ "}")
  Frame.Substitution.text text bindings

/-- A row can pass an earlier column as part of a larger name.
    Keep that column selectable until its own row supplies a value. -/
private def symbolicColumns (known : Thunk Captured) (loops : List Frame.Family) :=
  symbolic (if loops.tail.isEmpty then known else known.map fun args => loops.tail.foldl openColumns args)

private def fromLoops (read : Thunk Captured → String → List α) (known : Thunk Captured)
    (loops : List Frame.Family) (term : String) : List α :=
  if loops.isEmpty then read known term else
  let (known,terms) := loopRows (symbolic known) known loops term
  terms.toList.flatMap (read known)

/-- Pair a closed row's labels with its selected members before applying defaults. -/
private def projectedTerms (known : Thunk Captured) (loops : List Frame.Family)
    (fields : List String) (keys : Frame.Substitution.Bindings) (values : List String) :=
  if loops.isEmpty || !fields.any (·.contains '=') || !values.any (·.contains ':') then
    projectedCells fields keys values
  else
    let applyRow := fun (row : List String × List String) bindings =>
      (row.1.map (symbolic known · bindings),row.2.map (symbolic known · bindings))
    let (_,rows) := loopRows applyRow known loops (fields,values)
    rows.toList.flatMap fun (schema,cells) => projectedCells schema keys cells

private def selectedCodes (b : Review) (origin : Origin) (known : Thunk Captured)
    (loops : List Frame.Family) (term : String) (fixed : Frame.Substitution.Bindings := {}) (cell := false) : Observed :=
  if selectsCode term then fromLoops (selectableCodes b origin fixed cell) known loops term else []

private def closedKeyword? (s : TemplateDeclarations.Scope) (known : Thunk Captured) (key : String) :=
  if !key.contains '{' && !s.bindings.contains key then some key else
    let (inputs,values) := loopRows (symbolic known) known s.loops key
    if values.size == 1 && !inputs.get.contains values[0]! then values[0]? else none

/-- Select a uniform heading before reading sibling collections and signatures. -/
private def productRow? (known : Thunk Captured) (s : TemplateDeclarations.Scope) (row : Substring) :
    Option String := do
  let closed := fun (word : Substring) =>
    let key := word.toString
    (closedKeyword? s known key).getD key
  let mut word := row.takeWhile (!·.isWhitespace)
  let mut form := closed word
  let mut modifiers := ""
  let mut changed := form != word.toString
  for forms in [["pub"],"static" :: productAccess,["mobile"]] do
    unless forms.contains form do continue
    let rest := ({row with startPos := word.stopPos} : Substring).trimLeft
    if opaqueName form rest then break
    modifiers := modifiers ++ form ++ " "
    word := rest.takeWhile (!·.isWhitespace)
    form := closed word
    changed := changed || form != word.toString
  guard changed
  let expanded := withKeyword {row with stopPos := word.stopPos} (modifiers ++ form)
  guard (dataHead expanded.toSubstring.trimLeft)
  return expanded

/-- A tuple field belongs to the scope of the operand that supplied the
    tuple. Other columns name the inputs of this fragment. -/
private def columnResolver (known : Captured) (links : Links) (outer? : Option Projection)
    (tuples : Array OperandScope) : ColumnResolver :=
  let source := Thunk.mk fun _ => Std.HashMap.ofList (outer?.elim [] (·.inputs))
  let field := fun tuple? key =>
    if let some param := tuple? then
      let link? := input? links param
      let owner? : Option Link := do
        guard (!key.contains '{')
        let (i,_) ← link?.bind Link.tuple?
        let home ← tuples[i]?
        input? home.links.get key
      if let some a := owner? then (a.text,a.argument) else
        (key,link?.any Link.argument && (key.contains '{' || (input? source.get key).isSome))
    else
      let arg := argument? known key
      let link? := (input? links key).filter fun x => x.argument && !arg.any (·.literal)
      link?.elim ((arg.map (·.text)).getD key,false) fun l => (l.text,true)
  {field,tupleOnly := outer?.isNone,parameter := fun key => (input? known key).isSome}

private def selectorRows (f : Frame.DeclarationFamily) (slots : Keys) :=
  let use : Frame.DeclarationFamily.Use := {name := "",family := f,bindings := slots}
  let rows := use.rows
  fun i =>
    let call := use.atLine i rows
    -- The selected punctuation can precede unresolved row columns.
    -- Record its offsets here. Check joined names on the issued row.
    let origin := {number := f.firstLine+i,file := some f.file}
    (Frame.expandLine f.file origin f.body[i]! 0 (Frame.Assembly.bindings f.literal 0 i call.bindings)).toOption

/-- Keep one lazy traversal for all calls and headings in the body.
    Inlining the thunk lets each call repeat the traversal. -/
@[noinline] private def scopedSelectors (f : Frame.DeclarationFamily) (b : Review)
    (local_ : Captured) (identity : Thunk Frame.Substitution.Bindings) (project? : Option Projection)
    (defs : Thunk Frame.TemplateScope := .pure {}) (workerBodies := false)
    (links? : Option (Thunk Links) := none) (tuples : Array OperandScope := #[]) : Thunk Scopes :=
  let scope := fun file =>
    ({codes := b.books file,record? := fun n => ((b.names file).nominals[n]?).bind b.shapes.lookup?} : Frame.Family.Scope)
  let argument := fun key => (argument? local_ key).any fun a =>
    !a.literal || a.text.front == '[' && (input? (links?.elim b.supplied Thunk.get) key).any (·.argument)
  let catalog : String → Option Collection := fun key => do
    let arg ← catalogName f.definitionId local_ key
    guard (!arg.siblings.contains arg.text)
    -- The invocation has already selected its defaults. A whole
    -- marked field retains protection when a helper forwards the tuple.
    let tuple? : Option String := do
      guard (f.statements && arg.text.front == '(')
      let supplied := input? (links?.elim b.supplied Thunk.get) key
      guard (!supplied.any Link.argument)
      -- A literal tuple with no earlier syntax or column is already fixed.
      if let some (i,text) := supplied.bind Link.tuple? then
        if let some home := tuples[i]? then
          guard (text.contains '{' || !home.loops.isEmpty || home.family.parameters.any (!·.input.captured))
      let call ← (b.callPath? <|> b.tuplePath?).bind (·.issue true)
      let value ← input? call.use.bindings key
      guard (call.use.family.definitionId == f.definitionId && value.front == '(')
      let roles ← input? call.use.keys key
      return (Frame.RowBinding.compose (Site.token default value) roles.holes.reverse id fun i m part =>
        let left := value.toSubstring.drop (i-1)
        let whole := !Frame.Template.nameChar left.front && !Frame.Template.nameChar (left.drop (1+m.width)).front
        (if whole && m.spelling?.isSome then marker part else part,false)).text
    return ⟨scope arg.site.1,tuple?.getD arg.text,argument key⟩
  let catalogs : (Bool → Array String) → Catalogs := fun siblings loops input product => Id.run do
    let fixed := if project?.isSome then literals local_ else {}
    let (known,keys) := loopRows (symbolic (.pure local_)) (.pure local_) loops input
    let mut out := []
    for key in keys do
      let some target := catalogName f.definitionId known.get key | continue
      let here := scope target.site.1
      let open_ := argument key
      let sources := rowSources product target.text (if open_ then fun _ => #[] else siblings)
      for name in (catalogNames b fixed target sources).qsort (· < ·) do
        out := (⟨here,name,open_⟩ : Collection) :: out
    return out.reverse
  let provider : Thunk Frame.CodeProjection.Prefix := Thunk.mk fun _ =>
    let file := f.definitionId.1
    let shapes := {b.shapes with captured := (b.names file).nominals}
    {groups := {b.books file with products := .pure {shapes,headers := b.headers}}}
  Thunk.mk fun _ =>
    let links := links?.elim b.supplied Thunk.get
    let issue? := if project?.isSome || f.statements && !links.isEmpty then
      some (columnResolver local_ links project? tuples) else none
    -- A nested call can bind a static guard and its selector on
    -- the same row. A replaceable static argument stays open.
    let identity := if !f.statements || links?.isNone then identity else identity.map fun env =>
      f.parameters.foldl (init := env) fun m p =>
        if !(p.input matches .capture .constant) || (input? links p.key).any (·.argument) then m else
        match argument? local_ p.key with
        | some v =>
          if !v.issuedWord then m else
          let m := m.insert p.key v.text
          if p.key == Frame.Family.roleKey p.key then m.insertIfNew ("`" ++ p.key ++ "`") v.text else m
        | none => m
    -- Bind supplied punctuation before classifying the guard or forwarding
    -- its expression. Other components keep their original column suppliers.
    let operands? : Option (Array String) := do
      guard project?.isSome
      let slots := local_.filterMap fun key arg =>
        if (input? links key).all Link.argument then none else
          (arg.map (·.text)).filter fun t => t == "::" || t == "."
      guard (!slots.isEmpty)
      let row? := selectorRows f slots
      return f.body.mapIdx fun i text => ((row? i).map (·.text)).getD text
    let f := ({products? := operands?} : Scopes).declarations f
    let scan := scopes f identity catalog catalogs (productRow? (.pure local_)) defs provider workerBodies issue? fun k =>
      (input? links k).any fun a => a.argument &&
        (Frame.Family.inputName (Frame.Family.unbraced a.text) || Vive.Text.hasPair a.text '.')
    {scan with products? := scan.products? <|> operands?}

private structure CatalogReads where
  layouts : List TypeSelection := []
  direct : Observed := []
  cells : Observed := []
  bytes : Constants := []
  fields : Constants := []
  columnTypes : List IndexedRead := []

private def fieldLabels (b : Review) (site : Origin) (known : Thunk Captured) (key : String) : Constants := Id.run do
  let target? := if key.front == '{' then catalogName site known.get key else some {site,text := Source.labelPath key}
  let some ref := target? | return []
  let codes := b.books ref.site.1
  return (catalogNames b {} ref (rowSources false "" fun _ => #[])).toList.filterMap fun name => do
    guard (!b.sibling key name)
    let arity := match codes.namedRows? name with | some (.table t) => t.width | _ => 1
    let rows ← (({codes} : Frame.Family.Scope).rows name false arity).toOption
    return (name,toJson (rows.map fun r => r[0]!))

/-- Once emitted, a fixed sibling catalog supplies later cells.
    A generated type can refer to any catalog from the same call. -/
private def Review.withSiblings (b : Review) (inputs : Thunk Captured) (local_ : String → Bool) : Review :=
  {b with sibling := fun root name =>
    local_ (Source.labelPath name) && localRoot inputs.get root}

/-- A named collection can supply columns even to a nested literal row. -/
private def namedRows (g : Scopes) :=
  (g.sourceRows?.getD g.groups).any fun row =>
    !row.dependency.isEmpty && row.dependency.front != '['

/-- A caller can complete a private reference and begin another one.
    Keep eligible receivers separate from fixed inserted syntax. -/
private structure ProjectionInputs where
  open_ : Keys := {}
  fixed : Keys := {}

private def suffixExpression (text : String) :=
  text.startsWith "::" && text != "::" || text.front == '.' && text != "."

private def ProjectionInputs.defaults (inputs : ProjectionInputs) (known : Captured) :=
  inputs.open_.filterMap fun key _ =>
    ((argument? known key).map (·.writtenMember.2)).filter suffixExpression

private def projectionInputs (f : Frame.DeclarationFamily) (b : Review) : ProjectionInputs :=
  let open_ := f.parameters.foldl (init := ({} : Keys)) fun m p =>
    if p.input.captured || !b.supplied.isEmpty && !(input? b.supplied p.key).any (·.kind == .caller) then m
    else m.insert p.key p.key
  let fixed := b.supplied.filterMap fun _ arg =>
    if !arg.argument && suffixExpression arg.text then some arg.text else none
  {open_,fixed}

private def ProjectionInputs.targets (inputs : ProjectionInputs) (text : String) :=
  if inputs.open_.isEmpty then [] else
    (qualifierTargets text inputs.open_ (fun _ => true)).map Prod.snd

private def offeredPrice (b : Review) (site : Origin) (args : Thunk Captured) (term : String) : Observed :=
  let ts := Review.selectorTokens b args term (codeTokens site term)
  (openSelections b site (literals args.get) args ts (.offer true)).1

/-- Two visits can read the same label in distinct suppliers. Use the
    same display index in an operand and its forwarded condition. -/
private def receiverPrices (b : Review) (site : Origin) (term : String)
    (choices : List (String × Origin)) (providers : Std.HashMap String Nat) :
    Std.HashMap String Nat × Observed :=
  choices.foldl (init := (providers,[])) fun (seen,out) (name,home) =>
    let (next,shown) := priceName seen site home term
    (next,shownPrices shown (offeredPrice b home (.pure {}) name) ++ out)

private def projectedGuard (text : String) (supplied := false) :=
  (supplied || text.contains ':' || maskApplication text) &&
    Frame.FamilyDirective.control? text.toSubstring.trimLeft == some "if"

/-- A condition can qualify the family and select a field across
    whitespace. Retain each complete operand's written supplier. -/
private def guardTerms (site : Origin) (text : String) (start : Nat) (retain : Token → String → α) : List α := Id.run do
  let ts := (rejoinedTokens text (codeTokens site text) true).pop
  let mut out := []
  let mut stop := start
  for i in [start:ts.size] do
    if i < stop then continue
    let name := ts[i]!.text
    stop := i+1
    if let some label := Frame.CodeLabel.written? name ts stop 2 then
      stop := stop + label.extra
    else if name == "maskof" && ts[stop]?.any (·.text == "(") then stop := stop+1
    if stop > i+1 then
      if let some close := Frame.DeclarationFamily.partner? ts[stop-1]!.text then
        if let some last := Frame.elementEnd? ts stop [close] then
          stop := last+1
          let word := Frame.DeclarationFamily.tokenText {path := site.1,tokens := ts,pos := i} stop
          out := retain ts[i]! word :: out
          continue
    if ts[stop]?.any (·.text == ".") then stop := stop + 2
    let word := if stop == i+1 then name else String.join ((ts.extract i stop).toList.map (·.text))
    out := retain ts[i]! word :: out
  return out.reverse

private def guardOperands (site : Origin) (text : String) (start := 2) :=
  guardTerms site text start fun _ word => word

/-- An inserted expression can finish an existing member and begin
    a reference in its own module. Keep the site of each leading token. -/
private def boundGuards (f : Frame.DeclarationFamily) (args : Captured) (values : Keys) :=
  let names := f.parameters.foldl (init := values) fun names p =>
    if p.input.captured then names else names.insertIfNew p.key (marker p.key)
  let row? := selectorRows f names
  fun i => (row? i).elim #[] fun row =>
    (guardTerms f.definitionId row.text 2 fun t word =>
      let owner := issuedSlot row f.body[i]! t none fun key =>
        if (input? values key).isNone then none else (argument? args key).map (·.writtenMember.1)
      (word,owner)).toArray

/-- Shorthand uses the enclosing schema. A qualified member takes the
    scope of its leading component, including a supplied column. -/
private def projectedCodes (f : Frame.DeclarationFamily) (ids : Thunk Frame.Substitution.Bindings)
    (b : Review) (before : Nat → Review)
    (known : Thunk Captured) (g : Scopes) (outer? : Option Projection)
    (origins : Nat → String → CellSites) (receivers : Nat → String → List (String × Origin)) : CatalogReads := Id.run do
  if outer?.isNone && !g.groups.any (·.fields?.isSome) then return {}
  let nameOf := fun (args : Thunk Captured) (word : String) =>
    if word.contains '`' then slotName args.get word else word
  -- In a projected helper a private bare column and a supplied
  -- interpolation can have the same name. Only the exact hole replaces it.
  let bind := fun (field : Bool) (loops : List Frame.Family) (text : String) (env : Keys) =>
    let env := if !text.contains '{' || outer?.isNone && loops.tail.isEmpty then env else
      env.fold (init := env) fun acc col _ =>
        let exact := marker col
        let captured := if outer?.isSome then known.get.contains col else
          loops.any (fun l => l.names.contains exact)
        -- A supplied member already fixes the catalog. Its field can
        -- take a local ordinal while a differently quoted slot stays live.
        let acc := if !field && captured then acc.insertIfNew exact exact else acc
        if col.front != '`' then acc else
        let key := Frame.Family.roleKey col
        let hole := marker key
        if outer?.isSome && (input? known.get hole).isSome || !env.contains key &&
            loops.any (fun l => l.names.contains key || l.names.contains hole) then
          acc.insertIfNew hole hole else acc
    symbolic known text env
  let syntax_ := Thunk.mk fun _ => projectionInputs f b
  let guards := Thunk.mk fun _ => boundGuards f known.get syntax_.get.fixed
  let defaults := Thunk.mk fun _ =>
    let inputs := syntax_.get
    let defaults := inputs.defaults known.get
    if defaults.isEmpty then none else
      some (boundGuards f known.get (defaults.insertMany inputs.fixed.toList))
  let named := namedRows g
  let fixed := if outer?.isSome then literals known.get else {}
  let supplied := outer?.isSome && known.get.values.any (·.any fun a => a.text.contains ':')
  let site := outer?.elim f.definitionId (·.origin)
  let schema? := outer?.map fun p =>
    let inputs := Thunk.mk fun _ => Std.HashMap.ofList p.inputs
    (if p.siblings.isEmpty then b else b.withSiblings inputs p.siblings.contains,inputs)
  let mut providers : Std.HashMap String Nat := {}
  let mut out := []
  let mut columns := []
  let mut bytes := []
  let mut pieces : Std.HashSet (Nat × String) := {}
  let mut cells : Std.HashSet (Nat × String) := {}
  let mut inside := false
  for i in [:f.body.size] do
    let here := g.at? i
    let some schemas := outer?.map (·.fields) <|> here.bind (·.fields?) | continue
    let text := f.body[i]!
    let test := projectedDirective text.toSubstring.trimLeft
    if test && !projectedGuard text true then continue
    let targets := if test then syntax_.get.targets text else []
    let inserted := test && !syntax_.get.fixed.isEmpty
    let supplied := supplied || inserted
    if test && targets.isEmpty && !supplied && !text.contains ':' && !maskApplication text then continue
    let bound := if inserted then guards.get i else #[]
    let plain := if !test then Source.tokens text else if bound.isEmpty then guardOperands f.definitionId text else []
    -- A public default can introduce its own catalog. Keep the
    -- caller's other eligible choices at the original operand too.
    let bound := if targets.isEmpty then bound else defaults.get.elim bound fun read =>
      bound ++ (read i).filter (·.2.isSome)
    let values := if bound.isEmpty then plain else bound.toList.map Prod.fst ++ plain
    let values := if targets.isEmpty then values else values ++ targets.filter (!values.contains ·)
    if values.isEmpty then continue
    let loops := here.elim [] (·.loops)
    let b := before i
    let (column,inputs) := schema?.getD (b,known)
    for word in values, j in [:values.length] do
      let owner? := bound[j]?.bind Prod.snd
      let loops := here.elim [] (·.forTerm word)
      if word == "(" || word == ")" then
        inside := !test && word == "("
        continue
      let mut term := word
      let open_ := targets.contains word
      if open_ && !loops.isEmpty then
        let (index,prices) := receiverPrices b f.definitionId word (receivers i word) providers
        providers := index
        out := prices ++ out
      let prices := fun home args name =>
        let direct := selectableCodes b home fixed true args name
        if open_ then offeredPrice b home args name ++ direct else direct
      if inside then
        let key := (g.sites[i]?.getD 0,word)
        if pieces.contains key then continue
        pieces := pieces.insert key
      else if test && maskApplication word then pure ()
      else if let some (offset,_,_) := Frame.CodeColumns.operand? word then
        term := word.drop offset
      else if !open_ then
        if supplied then
          -- The approved input already records the bound prices of
          -- this expression. Its flattened text cannot distinguish a
          -- supplied catalog from a same-name catalog in the helper.
          if test && loops.isEmpty && (input? b.supplied word).any (fun link =>
              !link.reads.isEmpty && link.tuple?.any (fun (_,text) => text.front == '(')) then
            continue
          let read := suppliedCode b f.definitionId
          if !test || loops.isEmpty || !word.contains '.' then out := fromLoops read known loops word ++ out
          else
            let (args,terms) := loopRows (bind true loops) known loops word
            out := terms.toList.flatMap (read args) ++ out
        continue
      let root := fun (s : String) => if s.startsWith ".." then s.drop 2 else s
      let sites : CellSites := if let some home := owner? then {defaults := [home]} else
        if !named || loops.isEmpty || (root term).front != '{' then {} else origins i (root term)
      if loops.isEmpty && owner?.isNone then
        term := nameOf known term
        if inside then bytes := selectableBytes b f.definitionId fixed known term ++ bytes
        else out := prices f.definitionId known term ++ out
        continue
      let (args,terms) := loopRows (bind false loops) known loops term
      for name in terms do
        let name := nameOf args name
        let homes := sites.read (root name)
        for home in (if homes.isEmpty then [f.definitionId] else homes) do
          let receiver := root term
          -- A single supplied expression can name several private fields.
          -- Preserve their complete names under the supplier's key.
          let key := if owner?.isSome then marker (leadingName receiver) else receiver
          let (index,shown) := priceName providers f.definitionId home key
          providers := index
          if inside then
            for (label,value) in selectableBytes b home fixed args name do
              bytes := (shown label,value) :: bytes
          else
            let prices := prices home args name
            out := (if home.1 == f.file then prices else shownPrices shown prices) ++ out
    if test then continue
    let keys := here.elim ids.get (·.bindings)
    let values := if fixed.isEmpty then values else values.map fun v => Frame.Substitution.text v fixed
    for fields in schemas do
      for term in projectedTerms known loops fields keys values do
        let key := (g.sites[i]?.getD 0,term)
        if cells.contains key then continue
        cells := cells.insert key
        columns := selectedCodes column site inputs (here.elim [] (·.forTerm term)) term (cell := true) ++ columns
  return {direct := out,cells := columns,bytes}

private def matched (names : Frame.TypeNames) (lookup : String → Option String) (term : String) (selected := false) :
    List TypeSelection :=
  let term := renderedPattern term
  if term.contains '{' then
    -- A computed qualifier and member may read the same amount.
    -- Inner braces refer to inputs within one amount.
    let test? := if !term.contains '(' || !term.contains '.' then none else
      let (_,key) := term.foldl (init := (0,"")) fun (depth,text) c =>
        match c with
        | '{' => (depth+1,if depth == 0 then text.push c else text)
        | '}' => (depth-1,if depth == 1 then text.push c else text)
        | _ => (depth,text.push c)
      slotFilter? key fun slot =>
        if slot.startsWith "{(" && slot.endsWith ")}" then
          some fun _ digits => digits.toNat?.any fun k => k < UInt64.size && toString k == digits
        else none
    let keys := names.bindings.keys.toArray
    let selected := if let some test := test? then keys.filter test else choices term fun _ => keys
    let selected := selected.qsort (· < ·)
    selected.toList.filterMap fun n => (lookup n).map fun key => {key,selector? := some n}
  else (lookup term).toList.map fun key => {key,selector? := if selected then some term else none}

/-- A fixed operand binds before the generated declaration introduces its type parameters. -/
private def nominalMatches (providers : String → Frame.TypeNames) (arg : Fixed) :=
  arg.refs.flatMap fun (file,ty) =>
    let names := providers file
    matched names names.nominal? ty (arg.literal && !arg.tests.isEmpty)

private def numericReceiver? (a : Fixed) :=
  (bitsOwner? a.text).map fun text => {a with text}

private def suppliedTypes (b : Review) (a : Fixed) :=
  let a := (numericReceiver? a).getD a
  -- A complete local hole keeps its name. A prefix such as H_{tag}
  -- can select several declarations in the supplying file.
  let names := a.refs.map fun (file,ty) => (file,if !a.openWord && Frame.Family.bracedName ty then Frame.Family.roleKey ty else ty)
  nominalMatches b.providers {a with refs? := some names}

/-- Static inputs evaluate before interpolation. A static-to-static
    transfer evaluates the resulting word a second time. -/
private def wordRules (b : Review) (word : String → Bool) : String → Option SlotRule :=
  let source := fun key => ((input? b.supplied key).filter (·.argument)).map (·.text)
  let root := Core.deferredIndex fun _ => b.callPath?.elim {} fun path =>
    if path.steps.isEmpty then {} else staticSlots path.root
  fun slot =>
    let input := source slot
    let captured := word slot
    let supplied := input.any (fun key => (input? root.get key).isSome)
    -- A syntax copy keeps the site where the static word was evaluated.
    let recaptured := captured && supplied &&
      (input? b.supplied slot).bind (·.static?) != b.callPath?.map (·.root.definitionId)
    if !captured && !supplied then none else some fun earlier value =>
      let valid := value == "true" || value == "false" ||
        (!recaptured && Identifier.valid value true) ||
        value.toInt?.any (fun n =>
          (Frame.StaticWord.Integer.default (n < 0)).domain.contains n && toString n == value)
      valid && (input.isNone || earlier.all fun (other,v) =>
        source other != input || !(supplied || word other) || v == value)

private def offeredTypes (b : Review) (typed : TypeOperands) (a : Fixed) :=
  let refs := suppliedTypes b a
  -- Keep the imported spelling with its typed use on this row.
  let refs := if a.text.contains '{' || !b.callPath?.any (·.closed) then refs else
    refs.map fun ref =>
      if ref.selector?.isNone && b.display ref.key != a.text &&
          (b.providers a.site.1).nominal? a.text == some ref.key then
        {ref with selector? := some a.text}
      else ref
  if !a.text.contains '{' || a.text.contains '(' then refs else
  let word := fun slot => (input? typed slot).any (·.any (·.openWord))
  let static_ := wordRules b word
  -- A preceding open slot can leave a bounded catalog label inside
  -- the same name. Match its choices without forming their product.
  let rule := fun slot =>
    let choices := (input? typed slot).getD []
    let prior? := static_ slot
    if choices.isEmpty || choices.any (fun v => !v.literal || v.openWord || v.text.contains '{') then prior? else
    let offered := Std.HashSet.ofList (choices.map fun v => Source.labelPath v.text)
    some fun seen name => offered.contains name && prior?.all (fun test => test seen name)
  let test? := slotFilter? (renderedPattern a.text) rule
  test?.elim refs fun test => refs.filter fun ref => ref.selector?.all test

private abbrev TypeRows := List (Thunk (String → Nat → Bool) × List (String × Array (List Fixed)))
private abbrev TypeColumns := Keys × List Frame.Family × TypeOperands × TypeRows

/-- Keep the selected spelling and its supplier together until a use
    completes the name. A literal prefix belongs to the reader. -/
private def typeWords (site : Origin) (inputs : TypeOperands) (name : String)
    (columns? : Option TypeColumns) : List Fixed :=
  if let some values := input? inputs name then values else
  if !name.contains '{' then [] else
  let name := slotPrefix inputs name
  let holes := name.dropWhile (· != '{')
  let key := leadingName holes
  let values := (input? inputs key).getD []
  let rest := holes.drop key.length
  if !rest.contains '{' then
    values.filterMap fun a => composedName site (({} : Captured).insert key (some a)) name else
  let used := mentions (inputs.map fun k _ => k) {} rest
  let parts := inputs.filterMap fun k xs =>
    if xs.isEmpty || !used.contains k then none else some (if xs.tail.isEmpty then xs.head? else none)
  if values.isEmpty && parts.isEmpty then [] else
  -- Resolve private columns by their row slots. Keep the supplied
  -- markers intact until the first part determines the scope.
  let paired? : Option (List Fixed) := columns?.bind fun (words,rows,early,groups) => do
    guard (parts.values.any Option.isNone || rows.any (fun l => l.argument?.isSome || l.rows.size > 1))
    let rows := rows.filter (·.argument?.isNone)
    let args : Captured := early.filterMap fun _ xs => if let [a] := xs then some (some a) else none
    let names := (loopRows (symbolic (.pure args)) (.pure {}) rows (bound words name)).2
    let mut paired := []
    for term in names do
      -- A row with no supplied component stays private.
      unless term.contains '{' do continue
      let mut choices := [args]
      for (fixed,group) in groups do
        let fields := group.filter fun (k,_) => (term.splitOn k).length > 1
        let some (_,first) := fields.head? | continue
        let leading := fields.any fun (k,_) => term.startsWith k
        let selected ← (List.range first.size).mapM fun i => fields.mapM fun (k,cells) => do
          let [a] := cells[i]! | none
          return (k,if leading && fixed.get k i then {a with literal := true} else a)
        choices := selected.eraseDups.flatMap fun row => choices.map fun env =>
          row.foldl (init := env) fun env (k,a) => env.insert k (some a)
      for env in choices do
        let a ← composedName site env term
        paired := a :: paired
    return paired.reverse
  if let some paired := paired? then paired else
  let names := columns?.elim [name] fun (words,rows,_) =>
    let slots := words.map fun k slot => if (inputs.getD k []).isEmpty then slot else marker k
    let slots := if values.isEmpty then slots else slots.insert key key
    let rows := rows.filter (·.argument?.isNone)
    let bind := fun t (env : Keys) => bound (env.filter fun k _ => (inputs.getD k []).isEmpty) t
    (loopRows bind (.pure {}) rows (bound slots name)).2.toList
  let values := if values.isEmpty then [{site,text := key}] else values
  values.flatMap fun a => names.filterMap (composedName site (parts.insert key (some a)))

/-- Read the static inputs used by the body, annotations or a later
    default. A default can depend only on earlier parameters. -/
private def staticUses (f : Frame.DeclarationFamily) :=
  let keys := staticKeys (staticSlots f)
  let used := f.body.foldl (mentions keys) {}
  f.parameters.foldr (init := used) fun p used =>
    let used := if let .capture (.value (some ty)) := p.input then mentions keys used ty.val else used
    if (p.input matches .capture .constant) && !used.contains p.key then used
    else p.default?.elim used (mentions keys used)

private def readsType (issued : Thunk TypeOperands) (text : String) :=
  let head := text.toSubstring.trimLeft
  !Frame.FamilyDirective.starts head "expand" && (text.contains '{' || text.contains '`' || !issued.get.isEmpty) &&
    (text.contains '(' || text.contains '.' || text.contains ':' ||
      (Source.lineTokens head).any (fun word => word.front == '{' || issued.get.contains word))

private def inputTypes (f : Frame.DeclarationFamily) (b : Review) (inputs : Thunk Captured)
    (closed : Bool) (ty : String)
    (selected := fun name => f.parameters.any (fun p => p.key == name && !p.input.captured)) :=
  if Identifier.valid ty && !selected ty then plainLayouts ((b.providers f.file).nominal? ty).toList
  else
    let item := if ty.front == '&' then ty.drop 1 else ty
    let fallback := fun text =>
      (fixedArgument b f.definitionId inputs.get closed text).toList.flatMap (nominalMatches b.providers)
    match b.initializerChoices? with
    | none => fallback item
    | some issued =>
      let names := issued.get.types
      if b.callPath?.any (!·.closed) then
        let selected := names[ty]?.getD ((typeRoots [item] names.contains).flatMap (names.getD · []))
        -- A same-named overriding column can still contribute a
        -- different layout. Otherwise a bound operand settles its supplier.
        let exact := !b.callPath?.any (·.selected) && names[ty]?.any fun values =>
          values.all (fun a => !a.text.contains '{' && !(nominalMatches b.providers a).isEmpty) &&
            issued.get.fixed?.all (fun marked => marked.get[ty]? == some values)
        (if exact then [] else fallback item) ++ (selected.filter (·.text.front != '{')).flatMap (nominalMatches b.providers)
      else if let some values := names[ty]? then values.flatMap (nominalMatches b.providers) else
      -- Normalizing the type here would erase a protected input.
      let roots := typeRoots [item] names.contains
      if !roots.any names.contains then fallback item else
      roots.flatMap fun key =>
        match names[key]? with
        | none => fallback key
        | some roles => roles.flatMap (nominalMatches b.providers)

/-- A byte selector beginning with a supplied name follows its issuer.
    A literal prefix keeps the field writer's scope. -/
private def layoutInputs (inputs : Thunk Captured) (links : Thunk Links := .pure {}) : Thunk Captured :=
  inputs.map fun args => args.map fun k v => v.map fun a =>
    match a.workerRole? with
    | some src => {a with site := src.chosen.1,text := src.chosen.2,spelling? := none}
    | none => if a.literal && (links.get[k]?).any (·.argument) then {a with literal := false} else a

private def slotValue (site : Origin) (known : Captured) (word : String) :=
  (argument? known word).getD {site,text := word,literal := true}

/-- A leading slot supplies the whole name's origin. Resolve it once
    for each row of the nearest loop that binds it. -/
private def selectedSlot? (site : Origin) (known : Captured) (loops : List Frame.Family)
    (parts : Captured) (text : String) : Option (List Fixed) := do
  guard (text.front == '{')
  let key := leadingName text
  loops.findSome? fun l => do
    let j ← l.names.findIdx? (· == key)
    guard (!l.rows.isEmpty)
    let words := (l.rows.map (·[j]!)).toList.eraseDups
    return words.filterMap fun word =>
      let a := slotValue site known word
      composedName site (parts.insert key (some a)) text

/-- A layout chain can have an argument inside a field name. Keep the
    selected token for receiver parsing and vary only its open parts. -/
private def layoutFields (b : Review) (site : Origin) (inputs : Thunk Captured) (t : Token)
    (vary : Bool) (issued? : Option Fixed := none) : Token × List Token := Id.run do
  -- The dot protects a literal prefix even when an input with that
  -- name supplies a component later in the same selector.
  let member? : Option Fixed := if issued?.isSome || !t.text.contains '{' then none else do
    let stem := t.text.takeWhile (· != '{')
    guard (Identifier.valid stem)
    if !t.text.contains '(' then
      guard (inputs.get.contains stem)
      return {site,text := t.text}
    let ts := Frame.rowTemplate (codeTokens site t.text)
    let keys := formulaSlots inputs.get (literals inputs.get)
    let #[name,_] := computedNames (operandBooks b site inputs.get ts) keys (fun _ => false) ts | none
    return {site,text := name.text}
  let some arg := issued? <|> member? <|> if t.text.contains '{' then fixedArgument b site inputs.get true t.text
    else some ({site,text := t.text} : Fixed) | return (t,[])
  -- A leading unfilled slot belongs to the instantiation. Its
  -- completed layout cannot be looked up in the helper's file.
  if arg.emitted then return (t,[])
  let token := fun text =>
    let text := renderedPattern text
    match (b.providers arg.site.1).nominal? (Source.labelName text) with
    | some key => {t with text,role := .signatureType key}
    | none => {t with text}
  unless arg.text.contains '{' do return (token arg.text,[])
  let bind := fun keys =>
    if member?.isSome then (bound keys ("." ++ arg.text)).drop 1 else bound keys arg.text
  let field := token (bind (operandBindings inputs.get fun _ => true))
  unless vary do return (field,[])
  let parts := operandBindings inputs.get fun a => a.literal || a.text.contains '{'
  let pattern := Source.labelName (bind parts)
  unless pattern.contains '{' && !Frame.Family.bracedName pattern do return (field,[])
  let names := choices (renderedPattern pattern) fun _ =>
    (b.names arg.site.1).nominals.keys.toArray ++ b.headers.get.calls.packetKeys.toArray
  return (field,((names.qsort (· < ·)).toList.filter (· != field.text)).map token)

private def layoutField (b : Review) (site : Origin) (inputs : Thunk Captured) (t : Token) :=
  (layoutFields b site inputs t false).1

private def layoutResults? (calls : Frame.Callables) (file : String) (e : Vive.Surface.Expr) :
    Option (List (Option String)) := do
  let .call t _ := (match e with | .propagate _ x => x | x => x) | none
  let name ← (calls.definitions.getD file {}).procedures[Source.Targets.name t.text]?
  let c ← calls.find? (Source.Targets.bound name)
  if c.typeParams.isEmpty then return c.successResults.map (·.type)
  let scope := {calls with parameters := c.typeParams}
  return c.successResults.map fun r => do
    let ty ← scope.storageType? (← r.type)
    guard (Core.TypeGrowth.isGround ty)
    return ty.spelling

private structure LayoutSource where
  views : List Core.Ty
  raw : Bool
  typed : Bool

/-- A typed octet slice can adopt the other arm's byte layout. An
    open caller place can also supply a descriptor whose layout wins.
    Keep both possibilities until a field or a declaration fixes one. -/
private def layoutViews (f : Frame.DeclarationFamily) (b : Review) (e : Vive.Surface.Expr) : List Core.Ty :=
  (visit b.headers.get.calls e []).views
where
  declared (calls : Frame.Callables) (e : Vive.Surface.Expr) : List Core.Ty := Id.run do
    if let some [some ty] := layoutResults? calls f.file e then return (calls.storageType? ty).toList
    let (.name t,keys) := e.members Token.text | return []
    if Core.ByteLiterals.quoted t.text then return [.bytes]
    let param? := b.layout.worker?.bind fun h => (h.shape.inputs.find? (·.name == t.text)).map (·.ty)
    let captured? := (f.parameters.find? (·.key == t.text)).bind fun p =>
      match p.input with
      | .capture (.value (some ty)) => some ty.val
      | _ => none
    let some roots := b.layout.names.get? t.text <|> (param? <|> captured?).map (fun ty => [ty])
      | return [.bytes,.view false .octet,.slice .octet,.slice .bytes]
    return roots.filterMap fun ty => do
      let root := (b.providers f.file).annotation ty
      let name ← if keys.isEmpty then some root else (b.shapes.project root keys).toOption
      calls.storageType? name
  -- A held packed descriptor can lend raw bytes. A selection on the
  -- original octets can fill a typed view. Keep the distinction through
  -- each arm of a nested choice until its destination is known.
  source (views : List Core.Ty) (raw typed : Bool) : LayoutSource :=
    let open_ := views.isEmpty || views.any (·.packedFormat?.isNone)
    ⟨views,raw || open_,typed || open_⟩
  advance (calls : Frame.Callables) (src : LayoutSource) (e : Vive.Surface.Expr) : LayoutSource := Id.run do
    let views := src.views
    if let .index .. := e then return source (views.filterMap Core.Ty.sliceElement?) true false
    if let .field _ key := e then
      let next := views.filterMap fun ty => (calls.byteSelection? ty key).bind (Frame.Callables.ByteSelection.view? false)
      return if next.isEmpty then source (declared calls e) true false else source next.eraseDups false true
    let next := views.filterMap fun ty => (Frame.Callables.typedWindow? ty false none).map Prod.snd
    return source next.eraseDups true (e matches .window (.field ..) ..)
  choice (left right : LayoutSource) : LayoutSource :=
    let peers := right.views.filter fun ty => ty.readsOctets || ty == .slice .octet
    let select := fun (ty : Core.Ty) =>
      if ty == .slice .octet && !peers.isEmpty then peers
      else if ty == .slice .bytes && !peers.isEmpty && !right.views.contains ty then []
      else if ty == .bytes && !right.raw then []
      else if ty == .view false .octet && !right.typed then []
      else [ty]
    let views := if left.views.contains (.slice .octet) || left.views.length > 1 then
      (left.views.flatMap select).eraseDups else left.views
    ⟨views,left.raw && right.raw,left.typed && right.typed⟩
  visit (calls : Frame.Callables) (e : Vive.Surface.Expr) (path : List Vive.Surface.Expr) : LayoutSource :=
    let finish := fun root => path.foldl (advance calls) root
    match e with
    | .index parent .. | .window parent .. => visit calls parent (e :: path)
    | .field parent key =>
      if calls.byteName key then visit calls parent (e :: path) else finish (source (declared calls e) true false)
    | .call {text := "[]", ..} ⟨first :: _⟩ =>
      let bytes := (visit calls first []).views.any fun ty => ty == .bytes || ty == .view false .octet || ty == .slice .octet
      finish (source (if bytes then [.slice .bytes] else []) true false)
    | .call {text := "if word", ..} ⟨[_,yes,no]⟩ =>
      finish (choice (visit calls yes []) (visit calls no []))
    | _ => finish (source (declared calls e) (!(e matches .call .. | .propagate ..)) false)

/-- Read a possible field collision in the same layout as the caller.
    A declared packet retains its fields through cuts. -/
private def layoutOwners (f : Frame.DeclarationFamily) (b : Review) (ts : Array Token) (stop : Nat) :
    List Core.Ty := Id.run do
  let some first := Frame.Logical.Calls.receiverStart? ts stop | return [.bytes]
  let tokens := (ts.extract first stop).push {ts[stop]! with text := "<eof>"}
  let groups := (b.layout.worker?.map (·.shape.inputGroups)).getD {}
  let tokens := (Frame.Logical.InputGroup.bind f.file groups tokens).toOption.getD tokens
  let .ok (e,_) := Pass.finish (Vive.Surface.expression 1 <* expect "<eof>") {path := f.file,tokens}
    | return [.bytes]
  if !groups.widths.isEmpty then
    if let (.name t,keys) := e.members Token.text then
      if groups.widths.contains (".".intercalate (t.text :: keys)) then return []
  let views := layoutViews f b e
  return if views.isEmpty then [.bytes] else views

/-- Carry the selected view into the next selector. Parsing every prefix
    of a long typed selector chain would be quadratic. -/
private def layoutSelectors (f : Frame.DeclarationFamily) (b : Review) (types : Thunk Captured) (ts : Array Token)
    (home : Nat → Origin) (selected : Nat → Option (List Token) := fun _ => none) :
    Array (List TypeSelection) := Id.run do
  let fields := Core.deferredIndex fun _ => ts.mapIdx fun i t => layoutField b (home i) types t
  let calls := b.headers.get.calls
  let typed := !b.layout.names.isEmpty || b.layout.worker?.isSome || f.parameters.any (·.input matches .capture (.value (some _)))
  let mut at_ := 0
  let mut next : List Core.Ty := []
  let mut result := Array.replicate ts.size ([] : List TypeSelection)
  for i in [1:ts.size] do
    unless ts[i-1]!.text == "." && !ts[i+1]?.any (·.text == "(") do continue
    let receiver := Core.deferredIndex fun _ => layoutOwners f b fields.get (i-1)
    let mut views := []
    let mut refs : List TypeSelection := []
    let offered? := if home i == f.definitionId then selected i else none
    let variants := match offered? with
      | some names => names
      | none =>
        let (first,more) := layoutFields b (home i) types ts[i]! true
        first :: more
    for t in variants do
      let t := {t with text := Source.labelName t.text}
      let intrinsic := t.text == "bytes" || (Core.PackedFormat.scalar? t.text).isSome
      let packet := calls.packetKeys.contains t.text
      unless t.fieldOrigin.2.isSome || packet || intrinsic do continue
      let owners := if i == at_ then next else if typed || packet then
        receiver.get else [.bytes]
      for ty in owners do
        let some selection := calls.byteSelection? ty t | continue
        if let some view := selection.view? false then views := view :: views
        if intrinsic then continue
        if let some (.packet id) := ty.packedFormat? then
          if (calls.packets[id.val]?).any (·.contains t.text) then
            refs := {key := id.val} :: refs
            continue
        if let some key := t.fieldOrigin.2 then
          let selector? := if variants.tail.isEmpty then none else some t.text
          refs := {key,selector?} :: refs
    result := result.set! i refs.reverse.eraseDups
    if !views.isEmpty then
      at_ := i+2
      next := views.reverse.eraseDups
      -- Each intervening window retains this view's field layout.
      for _ in [i+1:ts.size] do
        unless ts[at_-1]?.any (·.text == "[") do break
        let cut := Vive.Surface.Parser.subscript (Vive.Surface.expression 1) <* expect "]"
        let .ok (.window ..,c) := Pass.finish cut {path := f.file,tokens := ts,pos := at_} | break
        at_ := c.pos+1
  return result

/-- Fields selected on the issued rows. A leading optional input can
    supply a fixed prefix while a later input remains open. -/
private structure BoundFields where
  refs : List TypeSelection
  closed : Bool
  exact : Bool
  prefixes : List String

-- A shared spelling must select both the operation and its type on the
-- same row. Separate inputs stay independently overridable.
private def operationFilter? (heads : Array String) (alternatives : List (String × String)) :
    Option (String → Bool) := do
  guard (alternatives.all fun (head,key) => (holeNames head).any (holeNames key).contains)
  let patterns := alternatives.map fun (head,key) => head ++ " " ++ key
  return fun label =>
    let candidates := heads.map fun h => h ++ " " ++ label
    patterns.any fun key => !(choices key fun _ => candidates).isEmpty

/-- Follow complete field paths on the same rows that bind the
    invocation. An open operand still needs its symbolic choices. -/
private def issuedLayouts? (b : Review) (path : CallPath)
    (mixed : Bool) (rows? : IssuedCall → Option (Array Frame.ExpandedRow))
    (input := false) : Option LayoutRead := do
  let file := path.root.file
  let layouts := b.headers.get.calls.byteLayouts
  let inputs := path.root.parameters.filterMap fun p =>
    if p.input.captured then none else some (Frame.Family.roleKey p.key)
  let openName := fun (sites : Array Frame.RowOrigin) (t : Token) =>
    inputs.contains (Frame.Family.roleKey t.text) &&
      (Frame.ownerAt? sites t.toSite).all fun o => o.inputs?.all (·.definition == path.root.definitionId)
  let guarded := mixed || path.guarded?.isSome
  -- Read the omitted invocation and its symbolic counterpart through
  -- the same binder. Each operand keeps the file that supplied it.
  let read : Invocation → Bool → Bool → Option BoundFields := fun node symbolic held => do
    let guarded? := if guarded || symbolic then some path.root else none
    let rows ← rows? (if guarded?.isSome then node.guardedCall else node.withConstants path.root)
    if guarded?.isNone then
      for row in rows.pop do
        guard (!(← (lex file row.text 1).toOption).any (openName #[row.origin]))
    let (sites,ts,_,_) ← (issuedSpelling file rows 0 true (offer := held) (guarded? := guarded?) (openRows := false)).toOption
    let ts := if symbolic then Frame.rowTemplate (node.residualTokens ts) else ts
    let mut start := 0
    let mut refs : List TypeSelection := []
    let mut closed := true
    let mut prefixes := []
    let mut exact := true
    for i in [:ts.size] do
      if i < start then continue
      let t := ts[i]!
      if t.text == "expand" then
        start := i+2+(Frame.Logical.signatureAt ts (i+1)).2
        continue
      if symbolic then
        -- The selector binder leaves computed indexes for the catalog reader.
        guard (t.text != "{")
        -- An unresolved private slot leaves the selection open.
        if t.text.contains Identifier.privatePrefix.front then
          guard (node.use.family.parameters.any fun p =>
            p.input.captured && Frame.Family.roleKey p.key == t.operandName.text)
      else
        guard (!t.text.contains '{')
        let root := if t.toSite.sourceLine < rows.size then t.operandName else t
        unless Identifier.validPath (Source.labelName root.text) true do continue
      let (arg,n) := Frame.Logical.signatureAt ts i
      start := i+n+1
      let supplier? := Frame.ownerAt? sites t.toSite
      let issuer := supplier?.elim file (·.file)
      let names := b.providers issuer
      let lookup := fun word => (names.nominal? (Source.labelName word)).filter layouts.contains
      if symbolic then
        let word := renderedPattern arg.text
        if word.contains '{' then exact := false
        for choice in word :: ((Identifier.qualified word).map Prod.fst).toList do
          if Frame.Family.bracedName choice then
            closed := false
          -- A leading syntax slot belongs to the caller. A name
          -- captured by an intervening static input has its own issuer.
          else if choice.front == '{' && supplier?.isNone then
            -- When just the later slot is supplied, the default prefix
            -- keeps its own scope. Rebind that omission below.
            let key := leadingName choice
            let rest := choice.replace key ""
            if rest.contains '{' || !rest.isEmpty && rest.front != '.' then
              prefixes := Frame.Family.roleKey key :: prefixes
          else if choice.contains '{' then
            refs := (matched names lookup choice).reverse ++ refs
          else if let some key := lookup choice then
            refs := {key} :: refs
      else
        if openName sites t then
          closed := false
          continue
        if !held && path.optional && guarded then
          let site := t.toSite
          let row := sites[site.sourceLine-1]!
          if ((row.token site.sourceColumn).operandUses row site.sourceColumn).any (suppliedOperand path.root) then
            closed := false
        if let some key := lookup arg.text then refs := {key} :: refs
        else if let some (owner,_) := Identifier.qualified arg.text then
          if let some key := lookup owner then refs := {key} :: refs
          else closed := false
    guard (symbolic || !refs.isEmpty || !ts.pop.any (fun t => t.toSite.sourceLine == rows.size))
    -- If a public input names a column, changing it can unbind a
    -- distinct protected use with the same sample spelling. Preserve
    -- the other lexical alternatives for an open field.
    if symbolic && closed && !exact then
      for row in rows.pop do
        unless row.text.contains '`' && Frame.FamilyDirective.control? row.text.toSubstring.trimLeft == some "for" do continue
        let words ← (lex file row.text 1).toOption
        let some stop := Frame.Family.loopSeparator? words 2 (fun _ => false) | continue
        let supplied := fun (t : Token) =>
          let col := t.sourceColumn
          ((row.origin.token col).operandUses row.origin col).any (suppliedOperand path.root)
        if words.any supplied 2 stop && words.any (fun t => t.text.startsWith "`") 2 stop then
          closed := false
          break
    return {refs := refs.reverse,closed,exact,prefixes := prefixes.eraseDups}
  let node ← (path.guarded?.getD path.call?).get
  let specialize := fun (keep : Frame.TemplateFormal → Bool) =>
    let parameters := path.root.parameters.map fun p =>
      if keep p then p else {p with default? := none}
    let first := CallPath.start {path.root with parameters} b.subject (.pure node.prepared.families.definitions)
    first.call?.get.bind path.issueFrom
  let symbolic : Thunk (Option BoundFields) := Core.deferredIndex fun _ => do
    let marked ← (← path.guardedInput? <|> path.marked?).get
    let mut offered ← read marked true false
    -- Keep this default in its defining scope. The other operands
    -- remain symbolic even when a caller supplies them through a range.
    for key in offered.prefixes do
      let some param := path.root.parameters.find? (fun p => Frame.Family.roleKey p.key == key) |
        offered := {offered with closed := false}
        continue
      if param.default?.isNone then continue
      -- A whole alias inherits its leading input, including through
      -- earlier aliases. Leave other defaults open so an override of
      -- a later component never acquires the prefix's scope.
      let omitted := path.root.parameters.foldr (init := [key]) fun p names =>
        if !names.contains (Frame.Family.roleKey p.key) then names else
          p.default?.elim names fun value => Frame.Family.roleKey value :: names
      let call? := specialize fun p => omitted.contains (Frame.Family.roleKey p.key)
      if let some more := call?.bind (fun call => read call true false) then
        let closed := offered.closed && more.closed && !more.prefixes.contains key
        offered := {offered with closed,refs := offered.refs ++ more.refs}
      else offered := {offered with closed := false}
    return offered
  -- A guarded projection with only literal fields already bound
  -- the omitted invocation. A replaceable field needs both views.
  let common? := if input || path.optional && !guarded then none else
    symbolic.get.filter fun r => r.closed && r.exact && !r.refs.isEmpty
  -- Replacing a list supplies all its cells. On the omitted path
  -- only earlier inputs can open a test in a literal row.
  let list? := fun (_ : Unit) => do
    let list := fun (p : Frame.TemplateFormal) => p.default?.any (·.startsWith "[")
    guard (path.root.parameters.any list)
    let fields ← read (← specialize list) false true
    guard (!fields.refs.isEmpty)
    return fields
  let concrete? := common?.orElse list? <|> read node false false
  let selection ← concrete? <|> symbolic.get
  let fixed := selection.refs
  -- When the receiver bound every field, its own rows determine the
  -- surviving layouts even if the caller can override an input.
  let covered := if selection.closed && (!path.optional || guarded) ||
      (!input && symbolic.get.any (·.closed)) then layouts.contains
    else (fixed.map TypeSelection.key).contains
  -- Passing a column fixes its layouts. Its receiving guard decides
  -- which labelled alternatives can reach an operand.
  let offered := if input && concrete?.isNone then fixed.filter (·.selector?.isNone)
    else if input || concrete?.isNone then fixed
    else fixed ++ symbolic.get.elim [] fun row => (row.refs.filter (·.selector?.isSome)).eraseDups
  return fun previous => offered ++ previous.filter fun ref =>
    if !fixed.isEmpty && ref.selector?.isSome && layouts.contains ref.key then !symbolic.get.any (·.closed)
    else !covered ref.key

private def inputFields (b : Review) (path? : Option CallPath) : InputFields :=
  fun key => Thunk.mk fun _ =>
    (path?.filter (·.selected)).bind fun path =>
      issuedLayouts? b path false (input := true) fun call => (call.inputRow? key).map call.headers.push

private def inputLayouts (b : Review) (fields : InputFields) (key : String) : LayoutRead :=
  fun previous =>
    if previous.any (fun ref => b.headers.get.calls.byteLayouts.contains ref.key) then
      (fields key).get.elim previous (· previous)
    else previous

/-- The steps of a closed, unguarded call fix each input's column rows.
    Reuse their selections across tuples and retain each tuple's other names. -/
private def sharedFields (b : Review) (path? : Option CallPath) (args : List Operand) :
    StateM Reads InputFields := do
  let read := inputFields b path?
  let some path := path?.filter (fun p => p.closed && p.selected && p.multiple && p.guarded?.isNone) | return read
  if b.headers.get.calls.byteLayouts.isEmpty then return read
  let key := (path.root.definitionId,b.subject,path.steps)
  if let some fields := (← get).inputFields[key]? then return fields
  let cells := Core.deferredIndex fun _ =>
    Std.HashMap.ofList (args.map fun p => (p.key,read p.key))
  let fields := fun k => cells.get[k]?.getD (read k)
  modify fun r => {r with inputFields := r.inputFields.insert key fields}
  return fields

private def staticLayouts (b : Review) (site : Origin) (slots : Keys) (issued : Thunk TypeOperands)
    (fallback : String → List TypeSelection) (ty : String) (annotation := false) :=
  if slots.isEmpty || (mentions slots {} ty).isEmpty then fallback ty else
  let bindings := issued.get
  (typeRoots [ty] bindings.contains).flatMap fun term =>
    if annotation && Identifier.valid term || (mentions slots {} term).isEmpty then fallback term else
    let selected := (b.initializerChoices?.bind fun a => a.get.types[term]?).getD []
    -- Replacing an unrelated default leaves this input bound. A
    -- column can still supply a second spelling at the same site.
    let settled := fun (a : Fixed) => !a.text.contains '{' &&
      -- The sample can retain the receiving parameter's bare spelling.
      !(a.text == Frame.Family.unbraced term && (input? bindings term).any (·.any (·.openWord)))
    if !selected.isEmpty && selected.all settled &&
        (!b.callPath?.any (·.optional) || !b.callPath?.any (·.selected) &&
          (b.initializerChoices?.bind (·.get.fixed?)).any fun marked => marked.get[term]? == some selected) then
      selected.flatMap (nominalMatches b.providers) else
    let refs := typeWords site bindings term none
    if refs.isEmpty then fallback term else refs.flatMap (offeredTypes b bindings)

/-- A plain value annotation keeps its lexical layout. An explicit
    slot can name a layout in the file receiving the static word. -/
private def annotationTypes (f : Frame.DeclarationFamily) (b : Review) (inputs : Thunk Captured)
    (issued : Thunk TypeOperands) (closed : Bool) : String → List TypeSelection :=
  let slots := Core.deferredIndex fun _ => staticSlots f
  let fallback := fun ty => inputTypes f b inputs closed ty
  fun ty =>
    if !(ty.contains '{' || ty.contains '`') || slots.get.isEmpty then fallback ty else
    let text := issuedPieces ty f.names.contains slots.get.contains
    let layouts := staticLayouts b f.definitionId slots.get issued fallback text true
    -- A quoted type without an issued layout still has a lexical spelling.
    if layouts.isEmpty && slots.get.contains ty && ty.front == '`'
    then fallback (Frame.Family.roleKey ty) else layouts

/-- A member may have an open suffix or receive call arguments later. -/
private def numericProperty? (name : String) (called caller : Bool) : Option Bool :=
  let matches_ := fun names => !(choices name fun _ => names).isEmpty
  if (called || caller) && (if name.contains '{' then matches_ #["from_bits"] else name == "from_bits") then
    some true else if called then none else
  let numeric := if name.contains '{' then matches_
    #["min","max","extent","inf","nan","bits","bit_width","bit_mask","msb_mask","is_signed",
      "fraction_bits","exponent_bits","exponent_bias"]
    else (NumericMember.named? name).isSome
  if numeric then some false else none

private def layoutOps :=
  (#[(.size : Source.LayoutQuery),.align,.plain,.width,.bitMask,.msbMask,.signed,
     .fractionBits,.exponentBits,.bias]).map Source.LayoutQuery.op

private def layoutHead (op : String) :=
  (Source.LayoutQuery.fromOp? op).isSome || op.contains '{' && !(choices op fun _ => layoutOps).isEmpty

/-- A physical procedure can write the operation after a label or
    without indentation. Read the same words as its procedure body. -/
private def physicalLayout? (issued : Thunk TypeOperands) (row : String) : Option String := do
  let (label?,op :: _ :: _ :: _) := Source.statement (Source.lineTokens row.toSubstring.trimLeft) | none
  guard (layoutHead op || issued.get.contains op)
  return if label?.isNone then row else (row.toSubstring.trimLeft.dropWhile (!·.isWhitespace)).toString

private def layoutFilter? (args : Thunk Captured) (loops : List Frame.Family)
    (name : TypeSelection) : Option (String → Bool) := do
  let op ← name.operation?
  let bind := symbolicColumns args loops
  let pair := fun (r : String × String) row => (bind r.1 row,bind r.2 row)
  let alternatives := (loopRows pair args loops (op,name.key)).2
  operationFilter? layoutOps alternatives.toList

/-- An inline layout instruction can be a match arm. The enclosing
    match determines whether its head instead calls a value worker. -/
private def armKind (f : Frame.DeclarationFamily) (line : Nat) (selector : String → String) : Frame.Logical.Layout.RowKind := Id.run do
  let mut indent := Frame.FamilyBody.padding f.body[line]!
  for off in [:line] do
    let row := f.body[line-off-1]!
    let margin := Frame.FamilyBody.padding row
    if margin ≥ indent || !Frame.FamilyBody.content row then continue
    let ts := (codeTokens f.definitionId row).pop
    if ts.isEmpty then continue
    if Frame.FamilyDirective.control row.toSubstring.trimLeft then
      indent := margin
      continue
    let header := Frame.rowTemplate ts
    let first := selector header[0]!.text
    let header := if first == "match" || first.contains '{' && !(choices first fun _ => #["match"]).isEmpty then
        header.modify 0 fun t => {t with text := "match"}
      else header
    let parent := Frame.Logical.Layout.Line.read header true
    return Frame.Logical.Layout.rowKind indent (Frame.Logical.Layout.enter parent indent [])
  return .statement

/-- Follow the types of layouts and conversions in source order. A forwarded
    expression and its type operands can come from different files. -/
private def layoutTypes (b : Review) (f : Frame.DeclarationFamily) (loops : List Frame.Family)
    (known : Thunk Captured) (text : String) (expressions : Links)
    (static_ := false) (caller := false) (issued : TypeOperands := {})
    (initializer := false) (slots : Keys := {}) (prior : Thunk TypeOperands := .pure {}) (row? : Option Nat := none) : List TypeSelection := Id.run do
  let b := if initializer || b.initializerChoices?.isNone then b else {b with initializerChoices? := none}
  unless caller || !issued.isEmpty || text.contains '.' || text.contains '(' || !expressions.isEmpty do return []
  unless b.hasTypes.get do return []
  let text := if issued.isEmpty && slots.isEmpty then text else
    issuedPieces text (fun k => issued.contains k || !slots.isEmpty && known.get.contains k)
      fun k => slots.contains k || issued.contains k && f.parameters.any (fun p => p.key == k && p.input matches .capture .constant)
  let site := f.definitionId
  let (types,liveName) := lexicalInputs f loops known
  let fallback := fun ty => inputTypes f b types true ty fun key => known.get.contains key && !liveName key
  let refs := fun ty =>
    if !issued.isEmpty then plainLayouts (typeRoots [ty] issued.contains)
    else staticLayouts b site slots prior fallback ty
  -- A caller can replace a syntax default or a whole row collection.
  -- A helper may receive only part of a name, as in `ops.{name}`.
  let fixed := fun key (value : Option Fixed) =>
    if value.any (·.literal) || f.parameters.any (fun p =>
        p.input.captured && Frame.Family.unbraced p.key == Frame.Family.unbraced key)
      then some (value.elim "" (·.text)) else
    match input? b.supplied key with
    | none => none
    | some a => if a.text.contains '{' then some a.text else if a.argument then none else value.map (·.text)
  let selector := fun (key : String) =>
    match input? known.get key with
    | some value => (fixed key value).getD (marker key)
    | none => if key.contains '{' then bound (known.get.filterMap fixed) key else key
  let query := fun key =>
    let key := selector key
    if key.contains '{' then !(choices key fun _ => #["sizeof","alignof","all_bits_valid"]).isEmpty
    else (Source.LayoutQuery.fromCall? key).isSome
  -- Read a whole application directly when no subexpression can supply
  -- another member or call. The token reader handles compound expressions.
  if expressions.isEmpty && text.endsWith ">()" then
    let app := text.dropRight 2
    let root := Text.before app '<'
    let count := app.contains '.' && (app.contains '[' || app.contains ',')
    if Identifier.valid root && query root && !count && !app.any (fun c => c == '(' || c.isWhitespace) then
      if let .ok [ty] := Core.TypeExpr.applicationArgs app root then return refs ty
  let .ok raw := lex site.1 text site.2 | return []
  let ts := if caller then rejoinedTokens text raw else Frame.rowTemplate raw
  let ts := b.initializerChoices?.elim ts fun names => initializerNames text ts fun key => names.get.types.contains key
  let ts := if issued.isEmpty then ts else initializerNames text ts fun key =>
    -- A module prefix can name no layout by itself.
    issued.contains key || text.contains '.' && issued.keys.any fun path =>
      path.startsWith (key ++ ".") || path.endsWith ("." ++ key)
  let ts := if text.contains '{' && Frame.Logical.CodeScope.Formula.present ts then
      let keys := loops.reverse.foldl (init := formulaSlots known.get (literals known.get)) fun keys l =>
        if l.argument?.isNone && l.rows.size == 1 then
          let cells := l.rows[0]!.map fun value => keys.getD value (bound keys value)
          keys.insertMany (Frame.Substitution.environment l.names cells) else
          l.names.foldl (fun m n => m.erase n) keys
      computedNames (operandBooks b site known.get ts) keys (fun k => known.get.contains k || issued.contains k) ts
    else ts
  let inputs := known.map fun keys => keys.map fun _ _ => "_"
  let shape := Thunk.mk fun _ =>
    -- Recognize a supplied array head before identifying computed counts.
    let args := ts.map fun t =>
      if (argument? known.get t.text).any (·.text == "array") then t.toSite.token "array"
      else if t.text.contains '{' then t.toSite.token "T" else t
    Frame.RowBinding.typeShape args (Frame.Dimension.uses args)
  let spelling := fun first stop => String.join ((ts.extract first stop).toList.map (·.text))
  -- An offered operation may acquire its call arguments in the caller.
  let property? := fun (j : Nat) => ts[j]?.bind fun t =>
    let name := Source.labelName (if t.text.contains '{' then selector t.text else t.text)
    let called := ts[j+1]?.any (·.text == "(")
    numericProperty? name called caller
  -- A live value can own the member even when its name is quoted.
  let member := fun (i j : Nat) => Id.run do
    let key := ts[i]!.text
    let owner := spelling i j
    if !issued.isEmpty then
      if f.statements && key.contains '{' && b.place key owner then return []
      if !f.statements && (argument? known.get owner).any (fun a => b.place key a.text) then return []
      return refs owner
    if static_ || (owner.contains '{' && (input? known.get key).isNone) then return refs owner
    if key.front == '`' then
      let name := Source.labelName key
      if known.get.contains name && liveName name then return []
    return inputTypes f b known true owner known.get.contains
  -- A caller can receive a whole type or a row of types. An application
  -- that the expression reader recognizes already owns its type arguments.
  let flat := caller && ts[0]?.all (·.text != "(")
  let mut through := 0
  let mut out := []
  let start := if !issued.isEmpty && Source.Bodies.logicalHead text.toSubstring.trimLeft then
      (Frame.Logical.Layout.Line.firstIndex? ts (fun _ t => t.text == "=>") 0).getD ts.size else 0
  let field := Core.deferredIndex fun _ => layoutSelectors f b (layoutInputs types) ts fun _ => f.definitionId
  -- Only a layout instruction's second operand is a type. A value
  -- expression can call an imported procedure named type.size.
  let instructions := row?.elim [] fun line =>
    let kind := if ts.any (·.text == "=>") then armKind f line selector else .statement
    Frame.RowBinding.layoutOperands ts kind fun j last? => do
      let token ← ts[j]?
      guard (token.text == "type" || token.text.contains '{' || known.get.contains token.text)
      let (_,extra) := Frame.Logical.signatureAt ts j
      let next := j+extra+1
      let op := selector (spelling j next)
      guard (next < ts.size && layoutHead op)
      let (first,stop) ← Frame.RowBinding.layoutOperand? ts j last? (fun _ => some next)
      return (first,stop,op)
  for i in [start:ts.size] do
    if let some (_,stop,op) := instructions.find? (·.1 == i) then
      if let .ok (true,c) := Pass.finish (Frame.skipWord [",",")"]) {path := site.1,tokens := ts,pos := i} then
        let roots := refs (spelling i (min c.pos stop))
        let roots := if !op.contains '{' then roots else roots.map fun r => {r with operation? := some op}
        out := roots :: out
    if i > 0 && (ts[i-1]!.text matches "." | "::") then
      if issued.isEmpty && ts[i-1]!.text == "." then
        if !field.get[i]!.isEmpty then out := field.get[i]! :: out
      continue
    if !issued.isEmpty && ts[i]!.text == ":" then
      -- Type normalization erases quoting. Match the input's original spelling.
      if let .ok (some _,c) := Pass.finish Frame.localAnnotation {path := site.1,tokens := ts,pos := i} then
        out := refs (spelling (i+1) c.pos) :: out
    let linked := if expressions.isEmpty then none else input? expressions ts[i]!.text
    if let some a := linked then out := a.layouts :: out
    let operand := caller && linked.isNone && through ≤ i && (i == 0 ||
      (ts[i-1]!.text matches "(" | "," | "[" | "<" | "&") || flat && ts[i-1]!.endColumn < ts[i]!.column)
    unless operand || ts[i+1]?.any (fun t => t.text matches "." | "<" | "(") do continue
    let (_,extra) := Frame.Logical.signatureAt ts i
    let pos := i+extra+1
    for j in [i+2:pos:2] do
      if let some call := property? j then
        out := (if call then refs (spelling i (j-1)) else member i (j-1)) :: out
    let some next := ts[pos]? | continue
    let root := ts[pos-1]!
    let stop? := if next.text != "<" then none else
      Parser.applicationEnd ts pos root next <|> Parser.applicationEnd shape.get pos root next <|>
        -- A whole type operand can close two applications with `>>`.
        if operand then Frame.DeclarationFamily.valueEnd shape.get flat true i i 0 ts.size true else none
    let some stop := stop? |
      let direct := operand && ((next.text matches ")" | "," | "]" | ">" | "<" | "[" | "<eof>") ||
        flat && root.endColumn < next.column)
      if direct || next.text == "(" then
        let word := spelling i pos
        if direct then
          let arg := argument? known.get word
          if let some a := arg.bind numericReceiver? then out := nominalMatches b.providers a :: out
          -- A caller can use a complete byte-field path in bytes.read or bytes.write.
          else if let some (name,_) := Identifier.qualified (arg.elim word (·.text)) then
            let layouts := b.headers.get.calls.byteLayouts
            unless layouts.isEmpty do
              let keys := match arg with
                | none => refs name
                | some a => nominalMatches b.providers {a with text := name,refs? := none}
              out := keys.filter (fun ref => layouts.contains ref.key) :: out
        -- An unfilled leading segment still has no declaration site.
        let openHead := direct && word.front == '{' && leadingName word != word &&
          (input? known.get (leadingName word)).isNone
        -- An unfilled name or public static word in a list has no
        -- layout of its own. Review the receiving column's uses.
        let openCell := direct && text.front == '[' &&
          (word.contains '{' && (Frame.Substitution.text word inputs.get).contains '{' ||
           (b.staticOrigin? (marker word)).isSome && (argument? known.get word).any (·.openWord))
        -- A scalar input to a primitive cast does not name a layout.
        -- Its explicit property and nested expression reads remain separate.
        let scalar := direct && i > 1 && ts[i-1]!.text == "(" && next.text == ")" &&
          (Frame.StaticWord.integer? ts[i-2]!.text).isSome && (b.staticOrigin? (marker word)).isSome
        unless scalar || openHead || openCell || Core.reservedTypeName root.text do out := refs word :: out
      continue
    through := max through stop
    if ts[stop]!.text == "." then
      if (property? (stop+1)).isSome then out := refs (spelling i stop) :: out
    else if extra == 0 && ts[stop+1]?.any (·.text == ")") && query root.text then
      let .ok [ty] := Core.TypeExpr.applicationArgs (spelling pos stop) "" | continue
      out := refs ty :: out
    else out := refs (spelling i stop) :: out
  return out.reverse.flatten

/-- Expressions with different arithmetic can share scalar code reads.
    Keep each catalog with its member. Layout queries use the full expression. -/
private def readTerms (text : String) (call? : Option Cursor := none) (types := false) : String := Id.run do
  if (!types && !text.contains ':') || text.contains '.' || text.contains '[' ||
      text.contains '<' && (call?.isSome || text.contains '>') then return text
  let (ts,start) : Array Token × Nat := match call? with
    | some c => (c.tokens,c.pos)
    | none =>
      let start := if text.startsWith "static if " then 2 else 0
      (Frame.rowTemplate ((lex "" text 1).toOption.getD #[]),start)
  -- Digits and operators determine the selected declaration.
  if text.contains '{' && Frame.Logical.CodeScope.Formula.present ts then return text
  -- A caller may use a name as a type. Keep its operand boundaries
  -- and the call heads when sharing reads across scalar literals.
  if types then
    if let some c := call? then
      return Frame.DeclarationFamily.tokenSpan c (c.tokens.size-1) "" fun text t gap =>
        (if gap then text.push ' ' else text) ++ (if t.text.front.isDigit then "0" else t.text)
  let mut terms := []
  for i in [start:ts.size-1] do
    let t := ts[i]!.text
    if t == "::" || i > 0 && ts[i-1]!.text == "::" then continue
    if ts[i+1]?.any (fun (t : Token) => t.text == "::") then
      if let some member := ts[i+2]? then terms := (t ++ "::" ++ member.text) :: terms
    else if t.contains '{' || Identifier.valid (Source.labelName t) true then
      terms := t :: terms
  return " ".intercalate terms.reverse

private abbrev ExpressionRows := Std.HashMap (Nat × Bool × String) CatalogReads

private def readOnce (site : Nat) (term : String) (read : String → CatalogReads) (suppliedRoot := false) :
    StateM ExpressionRows CatalogReads := do
  let key := (site,suppliedRoot,term)
  if let some item := (← get)[key]? then return item
  let item := read term
  modify (·.insert key item)
  return item

private def composed (k : String) := k.contains '{' && !Frame.Family.bracedName k

private def memberChoices (f : Frame.DeclarationFamily) (b : Review) (args : Captured)
    (catalog : Token) (ordinal : Array Token) (site : Site)
    (supplied? : Option Fixed := none) : Option (String × Array (String × Nat) × Bool) := do
  let book ← supplied? <|> catalogName f.definitionId args catalog.text
  let g ← (b.books book.site.1).group? book.text
  let scope : Frame.StaticWord.Scope := {codes := .pure (.ok (b.books f.file))}
  if let .ok n := Frame.StaticWord.named scope f.file ordinal site then
    let name ← g.spelling? (toString n.number)
    return (book.text,#[(name,n.number.toNat)],false)
  return (book.text,g.members,true)

/-- A public syntax default can copy a static name. An explicit
    override still chooses a caller-owned catalog, unless a later
    fragment has captured the name as static in its own scope. -/
private def Review.openCatalog (b : Review) (slot : String) :=
  b.syntaxInput slot && (b.staticOrigin? slot).all fun site =>
    b.callPath?.all (fun p => p.root.definitionId == site)

private def nameApplication (slots : String → Bool) (text : String) :=
  text.front != '(' && text.back == ')' &&
    let op := (text.takeWhile (· != '(')).trimRight
    op == "nameof" || op.contains '{' || op.contains '`' || slots op

/-- A literal prefix keeps the catalog in the issuer. Resolve its
    offered spellings before reading the ordinal in its own scope. -/
private def nameOperands (f : Frame.DeclarationFamily) (b : Review) (args : Thunk Captured)
    (text : String) (aliases : Links := {}) : Observed × List String := Id.run do
  let inputs := args.get
  let slots := Core.deferredIndex fun _ => staticSlots f
  let text := issuedPieces text inputs.contains fun k =>
    slots.get.contains k || inputs.contains k && !f.names.contains k
  let written := Frame.rowTemplate (codeTokens f.definitionId text).pop
  let some root := written[2]? | return ([],[])
  let operators := #["nameof"]
  let some op := selectedForm? inputs written[0]!.text operators (fun k => (input? inputs k).isSome)
    | return ([],[])
  let (_,suffix) := Frame.Logical.signatureAt written 2
  let key := String.join ((written.extract 2 (3+suffix)).toList.map (·.text))
  -- The module that captured a static name keeps it even if a
  -- later helper accepts that name as syntax.
  let start := leadingName key
  let operand? := input? slots.get start
  let marked := if key.front == '{' then key else marker start ++ key.drop start.length
  let owner? := b.staticOrigin? marked
  let ref? := owner?.map fun site => ({site,text := marked} : Fixed)
  let ref? := ref? <|> catalogName f.definitionId inputs key
  let some ref := ref? | return ([],[])
  let ref := if operand?.isSome then {ref with site := f.definitionId} else ref
  let chosen? := if !ref.text.contains '{' || !b.callPath?.any (·.closed) then none
    else b.initializerChoices?.bind fun issued => issued.get.types[key]?
  let ref := if let some [chosen] := chosen? then {ref with text := chosen.text} else ref
  let values := literals inputs
  let pattern := renderedPattern (bound values ref.text)
  let keys := catalogNames b values ref
  let keys := if !pattern.contains '{' then keys else
    let word := fun k => (input? slots.get k).isSome
    (slotFilter? pattern (wordRules b word)).elim keys keys.filter
  let some first := keys[0]? | return ([],[])
  let head := root.toSite.token (first.takeWhile (· != '.'))
  let terms := (written.map (Frame.RowBinding.token values)).modify 0 fun t => t.toSite.token op
  let terms := terms.extract 0 2 ++ #[head] ++ terms.extract (3+suffix) terms.size
  let some (catalog,ordinal) := Frame.StaticWord.nameOf? terms | return ([],[])
  -- Two static inputs can select the same member in different files.
  let role := (input? aliases start).elim start (·.text)
  let shown := catalogKey f.definitionId (Frame.Family.unbraced role) {ref with text := marked}
  let selections : List (String × Array Token × Int) := keys.toList.flatMap fun name =>
    let book := {ref with text := name}
    let selected? := memberChoices f b inputs catalog ordinal catalog.toSite (some book)
    selected?.elim [] fun (k,members,_) =>
      members.toList.map fun (member,n) => (member,#[catalog.toSite.token (shown (k ++ "::" ++ member))],Int.ofNat n)
  let open_ := (input? b.supplied (leadingName key)).any (·.argument)
  let members := if open_ && (owner?.isNone || b.openCatalog (leadingName marked)) then [] else selections.map Prod.fst
  return (selections.map Prod.snd,members)

private def emittedNames (f : Frame.DeclarationFamily) (b : Review) (args : Thunk Captured) (text : String) :=
  (nameOperands f b args text).1

private def integerDigits? (text : String) :=
  ((number.value? text).map Int.ofNat <|> Frame.primitiveCell? text).map toString

/-- A supplied input can name a type or its from_bits operation.
    Body reads consult only these bindings, never private locals. -/
private def syntaxOperands (f : Frame.DeclarationFamily) (b : Review) (scope : Thunk Captured)
    (passed : Captured := {}) : TypeOperands := Id.run do
  unless b.hasTypes.get do return {}
  let mut issued := {}
  let needed := Core.deferredIndex fun _ => staticUses f
  for p in f.parameters do
    if p.input matches .capture .constant then
      unless needed.get.contains p.key do continue
      let source? := if passed.contains p.key then none else p.default?
      let members := match b.supplied[p.key]? with
        | none => []
        | some link => match source? with
          | none => link.members
          | some text => if !link.argument && nameApplication scope.get.contains text then
              (nameOperands f b scope text).2 else []
      let fixed? := (b.supplied[p.key]?).bind fun a =>
        if a.argument then none else
        integerDigits? a.text <|> ((argument? scope.get p.key).filter (·.literal)).map (number.decimal ·.text)
      let items : List Fixed := if !members.isEmpty then
          members.map fun text => {site := f.definitionId,text,literal := true,openWord := true}
        else if let some text := fixed? then
          [{site := f.definitionId,text,literal := true}]
        else [{site := f.definitionId,text := marker p.key,literal := true,openWord := true}]
      issued := issued.insert p.key items
    if p.input.captured then continue
    -- A whole unsupplied name belongs to its caller. A literal
    -- prefix can still complete it in the declaring file.
    let arg := (argument? scope.get p.key).getD
      {site := f.definitionId,text := marker p.key,emitted := true,refs? := some []}
    issued := issued.insert p.key [arg]
  return issued

private def declarationCodes (f : Frame.DeclarationFamily) (b : Review)
    (known : Thunk Captured) (outer? : Option Projection) (r : Reads)
    (originals : Std.HashSet Nat) (origins : Nat → String → CellSites)
    (receivers : Nat → String → List (String × Origin))
    (statement : Review → List Frame.Family → String → CatalogReads) : CatalogReads := Id.run do
  let f := r.scopes.declarations f
  let before := fun site => b.withSiblings known fun name =>
    (r.scopes.earlier? site name).any (·.catalog)
  let collect := selectedCodes b f.definitionId known
  let headings := before f.body.size
  -- Declarations with independent rows need only their literal selections.
  let names := Thunk.mk fun _ => f.parameters.toList.map fun p => Frame.Family.roleKey p.key
  let related := fun k => composed k || names.get.contains (Frame.Family.roleKey k)
  let inRow := fun (g : TemplateDeclarations.Scope) (loops : List Frame.Family) (text : String) =>
    !g.assembly && outer?.isNone && g.fields?.isNone && !loops.isEmpty && (text.contains ':' || text.contains '.') &&
    (f.statements || g.body?.isSome || loops.any fun l => l.names.any related || l.rows.any (·.any related))
  -- Rebinding an input can change which catalog its interpolation selects.
  let fixed := Thunk.mk fun _ => (literals known.get).filter fun key _ =>
    !r.scopes.rebound.contains (Frame.Family.unbraced key)
  let atSite := fun site (text : String) =>
    let view := r.localCodes?.elim headings fun issued => b.withSiblings known (issued site)
    let g := (r.scopes.at? site).getD default
    if inRow g g.loops text then
      (statement view g.loops text).direct
    else selectedCodes view f.definitionId known g.loops text
  let numeric := fun loops (word : String) =>
    if word.contains '.' && b.hasTypes.get then
      fromLoops (fun args text => layoutTypes b f loops args text {} (static_ := true)) known loops word
    else []
  let mut out := []
  let mut layouts := []
  let mut cache : ExpressionRows := {}
  for i in [:r.scopes.groups.size] do
    let g := r.scopes.groups[i]!
    unless g.visible do continue
    let collect := g.body?.elim collect fun site loops text =>
      selectedCodes (before site) f.definitionId known loops text (if text.contains '{' then fixed.get else {})
    let parent := r.scopes.groups[g.parent]!
    let rows := (g.rows?.getD #[]).toList ++ g.collections.flatMap (·.2.toList)
    let cells := rows.flatMap (·.toList)
    let selector := if g.body?.isSome then g.dependency else g.selector
    let observe (site : Nat) (text : String) : StateM ExpressionRows CatalogReads :=
      let loops := r.scopes.groups[site]!.loops
      if inRow g loops text then
        readOnce site (readTerms text) (statement (g.body?.elim b before) loops)
      else pure {direct := collect loops text,layouts := numeric loops text}
    -- A projected guard uses the same supplied columns as the row it selects.
    let (control,next) :=
      if (outer?.isSome || g.fields?.isSome) && projectedGuard selector
          (outer?.isSome && selector.contains '.' && (guardOperands f.definitionId selector).any
            (fun term => (memberField? known.get term).isSome)) then
        ({layouts := numeric parent.loops selector : CatalogReads},cache)
      else (observe g.parent selector).run cache
    let (terms,after) := (g.definitions.toList.mapM fun (d : String × String) => observe i d.2).run next
    cache := after
    let reads := control.layouts ++ terms.flatMap (·.layouts)
    unless reads.isEmpty do layouts := reads :: layouts
    let header := match g.fields?,parent.fields? with
      | some choices,none => (choices.flatMap Frame.CodeColumns.constants).flatMap fun (_,value) =>
          value.toList.flatMap (selectedCodes (before g.site) f.definitionId known parent.loops (cell := true))
      | _,_ => control.direct
    -- A closed statement has already priced its assigned word.
    -- A symbolic copy of that same initializer can open the other columns.
    let prices := if originals.isEmpty then terms.flatMap (·.direct) else
      (g.definitions.toList.zip terms).flatMap fun ((name,text),term) =>
        let sites := (r.scopes.words.getD i []).filter fun (_,key,value) =>
          key == Frame.Family.unbraced name && text == value
        if !sites.isEmpty && sites.all (fun entry => originals.contains entry.1) then [] else term.direct
    out := header ++ cells.flatMap (collect parent.loops) ++ prices ++ out
    if !f.statements && g.body?.isNone then
      for (_,term) in g.definitions do
        if term.startsWith "nameof" then
          out := fromLoops (emittedNames f b) known g.loops term ++ out
  for (d,_) in r.data do
    let site := d.header.number-1
    out := (dataTypes d).2.flatMap (atSite site) ++ out
    if (Frame.CodeColumns.schema? d).isSome then
      let select := selectedCodes (before site) f.definitionId known ((r.scopes.at? site).elim [] (·.loops)) (cell := true)
      let mut seen : Std.HashSet String := {}
      for row in d.body.extract 1 d.body.size do
        for value in row.words.tail do
          if value.contains ':' && !seen.contains value then
            seen := seen.insert value
            out := select value ++ out
  let identity := placeholders f
  let projected := projectedCodes f identity b before known r.scopes outer? origins receivers
  let mut fields := []
  let mut seen : Std.HashSet (Nat × String) := {}
  for (site,text) in r.patterns do
    unless outer?.isSome do
      let staged := Source.projectedCollection f.body[site]!.toSubstring.trimLeft
      let deferred := staged && (r.scopes.columns? (site+1)).isSome
      if deferred && !text.contains '<' then continue
      let layout := r.typedPatterns[site]?.elim text (·.resolved)
      let head := layout.toSubstring
      if staged || Source.codesHead head || Source.staticTable head || Source.Headers.numericTableHead head then
        -- Read cells at this declaration, before a later catalog can shadow them.
        let group := r.scopes.at? site
        let loops := group.elim [] (·.loops)
        let select := fun term cell => selectedCodes (before site) f.definitionId known loops term (cell := cell)
        unless deferred do out := select text false ++ out
        unless layout.contains '<' && !(r.scopes.columns? (site+1)).any (!·.isEmpty) do continue
        let keys := group.elim identity.get (·.bindings)
        let supplied := suppliedWord keys.contains "columns"
        let lines := (layout.splitOn "\n").toArray
        let words := Source.catalogWords lines[0]!.toSubstring
        let words := if words.head? == some "static" then words.tail else words
        let choices := selectedColumns words keys.contains
        let head := choices.head?.elim words (words.take 2 ++ ·)
        let rows := Frame.CodeLookup.vocabulary f.file lines 0 head
        let schema := (rows[0]?.map (·.words)).getD []
        if schema.head?.any (fun key => key == "columns" || supplied key) then
          let alternatives := ("columns" :: schema.tail) :: choices.tail
          for row in rows.extract 1 rows.size do
            for columns in alternatives do
              for term in projectedTerms known loops columns keys row.words do
                out := select term true ++ out
        continue
      out := atSite site text ++ out
      if text.contains '.' && Source.Headers.productHead head then
        for key in fieldSources text do
          let id := (r.scopes.sites[site]?.getD 0,key)
          if seen.contains id then continue
          seen := seen.insert id
          let loops := (r.scopes.at? site).elim [] (·.loops)
          let view := b.withSiblings known fun name =>
            (r.scopes.earlier? site name).any fun d => d.catalog || d.deferredFields
          fields := fromLoops (fieldLabels view f.definitionId) known loops key ++ fields
  for h in r.headers do
    let types := frameTypes h.shape.declaration.procedure.get!.frame
    out := types.eraseDups.flatMap (atSite h.site) ++ out
  return {projected with direct := projected.direct ++ out,fields,layouts := layouts.reverse.flatten}

private def constants (values : Observed) : Constants :=
  values.map fun (ts,n) => (String.join (ts.toList.map (·.text)),integerJson n)

/-- A field completes the original supplied member even
    after a static word or column copies its value. -/
private def forwardedMembers (b : Review) (site : Origin) (args : Thunk Captured) (term : String) :=
  if !term.contains '.' || args.get.isEmpty then [] else
    (guardOperands site term 0).flatMap fun word =>
      if word.contains '.' && !word.contains ':' then suppliedCode b site args word else []

/-- Match supplied names and expressions at selector roots. Direct
    reads also supply scalar values. Open selectors can describe several. -/
private def operandCodes (b : Review) (site : Origin) (args : Thunk Captured) : String → Bool × Observed :=
  let fixed := Thunk.mk fun _ => literals args.get
  let indirect := Thunk.mk fun _ => args.get.values.any fun a => a.any (·.text.contains '{')
  fun term =>
    let selected := forwardedMembers b site args term
    if indirect.get then (false,selected ++ selectableCodes b site fixed.get false args term (some (suppliedCode b site args))) else
    let open_ := term.contains '{'
    let reads := selectedCodes b site args [] term (if open_ then fixed.get else {})
    (selected.isEmpty && !open_ && !term.endsWith "::[]",selected ++ reads)

private def operandReads (b : Review) (site : Origin) (args : Thunk Captured) :=
  Prod.snd ∘ operandCodes b site args

/-- Read each bound default as a unit. A tuple can supply both a
    catalog and a member. Its token sites retain the catalog's issuer. -/
private def initializerReads? (b : Review) (site : Origin) (ambient : Thunk (Array String)) (text : String) :
    Option (Observed × List IndexedRead) := do
  let issued ← b.initializerChoices?
  let rows ← issued.get.defaults[text]?
  if b.priced then return ([],[])
  let written := Frame.rowTemplate (codeTokens site text).pop
  let mut reads := []
  let mut columns := []
  for row in rows do
    -- A synthesized argument belongs to the eventual caller. A literal
    -- supplied by the same column can still select a private declaration.
    let hidden? := if row.offered then some (fun t : Token => (Frame.ownerAt? row.sites t.toSite).isNone) else none
    -- An unbound name is still tokenized into its braces and letters.
    let ts := if row.tokens.any (·.text == "{") && !ambient.get.isEmpty then
      Frame.rowTemplate row.tokens else row.tokens
    let (values,fields) := openSelections b site {} (.pure {}) ts (.initializer row.sites written (fun k => ambient.get.contains k))
      hidden? (joint := row.offered)
    reads := values ++ reads
    columns := fields ++ columns
  return (reads,columns)

private def literalName (f : Frame.DeclarationFamily) (name : String) :=
  Identifier.valid name && !f.parameters.any (·.key == name)

private def CatalogReads.report (r : CatalogReads) (row : Json) (spell : String → String)
    (inherited : Constants := []) (imports : List String := []) (selectors : Array Json := #[]) :=
  let selectors := selectedImports r.layouts spell selectors
  let row := if selectors.isEmpty then row else row.setObjVal! "matchedImports" (.arr selectors)
  -- Switching two imports can change a default without changing the reached set.
  let refs := r.layouts.map (spell ∘ TypeSelection.key) ++ imports
  let row := if refs.isEmpty then row else row.setObjVal! "references" (toJson refs)
  let values := constants r.direct ++ inherited
  let row := if values.isEmpty then row else row.setObjVal! "constants" (Json.mkObj values)
  let row := if r.fields.isEmpty then row else row.setObjVal! "fieldGroups" (Json.mkObj r.fields)
  let row := if r.columnTypes.isEmpty then row else reportIndexes row r.columnTypes
  if r.bytes.isEmpty then row else row.setObjVal! "byteSplices" (Json.mkObj r.bytes)

private def omitted (arg : Operand) := arg.begin_.pos == arg.last.pos

private def substitute (text : String) (keys : Frame.Substitution.Bindings) :=
  if keys.isEmpty then text else match keys[text]? with
    | some value => value
    | none => if Identifier.valid text then text else Frame.Substitution.text text keys

private def operandText (p : Operand) :=
  if !p.text.isEmpty then p.text else if p.last.pos == p.begin_.pos+1 then
    p.begin_.tokens[p.begin_.pos]!.text else Frame.DeclarationFamily.tokenText p.begin_ p.last.pos

private def constrains (links? : Option Links) (p : Operand) :=
  match p.input with
  | .text => false
  | .capture (.value ty?) => ty?.isSome
  | .capture _ => links?.all fun values =>
    let a : Link := values[p.key]!
    a.argument && a.kind != publicSupply p.input

private def usedInputs (args : List Operand) (links? : Option Links := none) : Std.HashSet String := Id.run do
  let keys := args.foldl (init := ({} : Frame.Substitution.Bindings)) fun names p =>
    if omitted p then names else names.insert p.key p.key
  let mut earlier : Frame.Substitution.Bindings := {}
  let mut used := {}
  for p in args do
    if let .capture (.value (some ty)) := p.input then
      used := mentions keys used ty.val
    if !omitted p && constrains links? p then used := used.insert p.key
    if omitted p then used := mentions earlier used p.text
    else earlier := earlier.insert p.key p.key
  return used

private structure NestedUse extends Selection where
  target : String
  operands : List Operand
  row? : Option (String × String)
  enclosing? : Option (Captured × Links)
  /-- Only inputs filled by the marker use this earlier caller. -/
  marker? : Option OperandScope := none

private def rowReads (loops : List Frame.Family) (text : String) :=
  loops.any fun loop =>
    loop.names.contains text || !Identifier.valid text &&
      !(mentions (Frame.Substitution.environment loop.names loop.names) {} text).isEmpty

private def NestedUse.readInputs (call : NestedUse) :=
  let f := call.family
  let keys := Frame.Substitution.environment f.names f.names
  f.body.foldl (mentions keys) (usedInputs call.operands)

/-- Apply a single row directly. Across a collection, an unused parameter
    can keep its symbolic spelling in every invocation. -/
private def bindRows (call : NestedUse) (loops : List Frame.Family) :=
  let f := call.family
  let used := Thunk.mk fun _ => call.readInputs
  call.row?.isSome || loops.all (·.rows.size == 1) || call.operands.any fun p =>
    !omitted p && rowReads loops (operandText p) && (f.assembly ||
      f.body.any (fun s => Frame.FamilyDirective.invokes s.toSubstring) || used.get.contains p.key)

private abbrev ColumnScope := Keys × List Frame.Family × Keys

/-- A tuple and an enclosing column can repeat a written name.
    Their selected cells still belong to distinct rows. -/
private structure ColumnMatch where
  column : String
  operand : String
  depth? : Option Nat := none
  keepsHole : Bool := false
  deriving BEq, Inhabited

private abbrev ColumnPath := List ColumnMatch
private abbrev ColumnGroups := Array (ColumnMatch × ColumnPath)

private def addColumn (groups : ColumnGroups) (pair : ColumnMatch) (label := pair.operand) :=
  let id := {pair with operand := label}
  match groups.findIdx? (·.1 == id) with
  | some i => if groups[i]!.2.contains pair then groups else groups.modify i fun g => (id,pair :: g.2)
  | none => groups.push (id,[pair])

/-- The same root can denote separate cells after substituting an input. -/
private def hasPeer (l : Frame.Family) (column root : String) :=
  l.names.size > 1 && l.names.any (fun k => k != column && Frame.Family.roleKey k == root)

private def suppliedList (l : Frame.Family) :=
  l.sites matches .common (some _) _

/-- The caller can replace the entire collection and add ordinals. -/
private def openOrdinal (links : Links) (l : Frame.Family) :=
  (l.sites matches .common _ (some _)) &&
    (l.argument?.bind (input? links)).any (fun a => a.argument && a.text.front != '[')

/-- Assign each column its own slot. An inner selector is read using
    the preceding columns, before its new names enter scope. -/
private def indexColumns (loops : List Frame.Family) (marks : Keys)
    (column : String → String) (aliases : Keys → Keys)
    (same : ColumnPath := []) (heading? : Option Keys := none)
    (earlier : List String := []) : ColumnScope := Id.run do
  let resolve := fun (words : Keys) (slots : List (String × String)) =>
    slots.foldr (fun (name,slot) env => env.insert name slot) words
  let mut selected := []
  let mut marks := marks
  let mut prior? := heading?
  let mut names : Keys := {}
  let mut indexed := []
  -- When each column has one fixed cell, index its value instead of
  -- a name to restore. Read all cells before installing the new row.
  -- An open name in a later list can still use an earlier input
  -- through a column. Keep its slots until all components are bound.
  let fixed := earlier.isEmpty && heading?.isNone && loops.all fun l =>
    l.argument?.isNone && l.rows.size == 1 && !l.rows[0]!.any composed
  for l in loops.reverse, depth in [:loops.length] do
    let rows := if depth == 0 then l.rows else
      let names := resolve (prior?.getD marks) selected
      -- Only marked columns fill the remaining holes in a supplied list.
      let supplied := suppliedList l
      let holes := Thunk.mk fun _ => if supplied then
        names.filter (fun k _ => k.front == '{') else aliases names
      let bind := fun (cell : String) =>
        if supplied && !cell.contains '{' || l.argument?.isSome && composed cell then cell else
        substitute cell (if cell.contains '{' then holes.get else names)
      if earlier.isEmpty then l.rows.map (·.map bind) else
      -- A later selector can still use the name the caller supplied
      -- before the column was bound. Keep its cells together.
      let prior := holes.get.filter fun k _ => !earlier.contains (Frame.Family.roleKey k)
      l.rows.flatMap fun row =>
        let selected := row.map bind
        let before := row.map fun cell =>
          if cell.contains '{' then substitute cell prior else
          if earlier.contains (Frame.Family.roleKey cell) then cell else bind cell
        if selected == before then #[selected] else #[selected,before]
    let cells := if fixed then rows[0]!.map (substitute · names) else #[]
    let mut cols := #[]
    for k in l.names do
      if k == "_" then
        cols := cols.push k
        continue
      let slot := marker (toString names.size)
      let value := if fixed then cells[cols.size]?.getD slot else
        if heading?.isSome then marker k else k
      names := names.insert slot value
      let key := column k
      marks := marks.insert key slot
      prior? := prior?.map (·.insert key slot)
      cols := cols.push slot
    -- Tuple columns enter scope together. Apply aliases to the
    -- completed row before the next selector reads its names.
    unless same.isEmpty do
      for key in l.names, slot in cols do
        for ⟨binder,operand,depth?,keepsHole⟩ in same do
          if binder == key && depth?.all (· == depth) then
            if keepsHole then
              let hole := marker operand
              marks := marks.insertIfNew hole hole
            if depth?.isSome then selected := (operand,slot) :: selected
            else marks := marks.insert operand slot
    unless fixed do indexed := {rows,names := cols,argument? := l.argument? : Frame.Family} :: indexed
  let resolved := aliases (resolve marks selected)
  if fixed then return (resolved.map (fun _ slot => names.getD slot slot),[],{})
  return (resolved,indexed,names)

/-- One loop without braced columns can use its exact operand spellings. -/
private def exactColumns : List Frame.Family → Bool
  | [l] => !l.names.any (fun n => n.front == '{')
  | _ => false

/-- A fresh literal cell supplies one complete input. Each expansion
    lists the layouts of its own invocation. A name that can bind
    again needs the full projection. -/
private def NestedUse.literalInitializers (call : NestedUse) (caller : Frame.DeclarationFamily)
    (column : Frame.Family) :=
  let g := call.family
  initializerBody g &&
    (column.rows.all fun cells => cells.all fun name =>
      Identifier.valid name && !g.names.contains name &&
        !caller.names.contains name && !column.names.contains name) &&
    call.operands.all fun p =>
      Identifier.valid p.key true &&
      if !p.input.captured then !omitted p && column.names.contains (operandText p)
      else match p.input with
        | .capture (.value (some ty)) => omitted p && ty.val == "word" &&
            !p.text.contains '`' && (p.text.endsWith ".extent" || p.text.startsWith "sizeof<")
        | _ => !omitted p

/-- A braced input leaves its unbraced column private. In an
    interpolated name, a quoted piece can read that column. -/
private def privatePiece? (names : List String) (input n : String) : Option String := do
  guard (input.front == '{' && n.front == '`' && !names.contains n)
  let root := Frame.Family.roleKey n
  guard (names.contains root)
  return if input == marker n && names.contains (marker root) then marker root else root

private def privateColumns (f : Frame.DeclarationFamily) :=
  f.statements && f.parameters.all (·.input.captured)

private def inputKeys (f : Frame.DeclarationFamily) (known : Captured) :=
  let inputs := known.map fun key _ => key
  if !f.statements then inputs else f.locals.keys.foldl (fun env key => env.insert key key) inputs

/-- A range asks for a column by its public label before the helper
    substitutes that column in a type, catalog or nested operand. -/
private def rangeInputs (f : Frame.DeclarationFamily) (known : Captured) :=
  let inputs := inputKeys f known
  let spans := f.locals.spans
  if spans.size < 2 || spans.all (fun p => inputs.contains p.1) then inputs else
  let slots := spans.foldl (init := ({} : Std.HashSet String)) fun names p => names.insert p.1
  Frame.DeclarationFamily.foldColumnLabels inputs slots inputs fun names k => names.insert k (marker k)

/-- Keep bare defaults and explicit slots distinct. A completed catalog
    or type name can itself select a column in the caller's row. -/
private def renderOperand (f : Frame.DeclarationFamily) (supplied : Captured)
    (choices? : Option (Thunk IssuedDefaults)) : String → Keys → String :=
  let hints := Thunk.mk fun _ => supplied.filterMap fun _ a => a.bind (·.spelling?)
  fun text keys => Id.run do
    let issued? := (choices?.map (·.get.types)).filter (!·.isEmpty)
    if let some [value] := issued?.bind (fun names => names[text]?) then return value.text
    if issued?.isNone && (!text.contains '{' || hints.get.isEmpty) then return substitute text keys
    let args := hints.get.filter fun k _ => keys.contains k
    let env := args.fold (init := keys) fun m k h =>
      if h.exact && keys[k]!.front != '`' then m else
      let bind := fun (m : Keys) slot =>
        if keys.contains slot && k != slot then m else h.whole?.elim m (m.insert slot ·.2)
      let m := bind m (marker k)
      if k.front == '`' then bind m (marker (Frame.Family.roleKey k)) else m
    -- An unbound quote can supply a lexical catalog and a different
    -- interpolated component in the same default.
    let contextual := args.fold (init := false) fun b k h =>
      b || !h.late.isEmpty || h.exact && keys[k]!.front == '`'
    unless contextual || issued?.isSome do return substitute text env
    let ts := Frame.rowTemplate (codeTokens f.definitionId text)
    let ts := issued?.elim ts fun names => initializerNames text ts names.contains
    let mut pos := 1
    let mut out := ""
    for i in [:ts.size] do
      let t := ts[i]!
      if let some [value] := issued?.bind (fun names => names[t.text]?) then
        out := out ++ substitute ((text.drop (pos-1)).take (t.column-pos)) env ++ value.text
        pos := t.endColumn
        continue
      if t.text.front != '{' || i > 0 && ["::","."].contains ts[i-1]!.text then continue
      let key := leadingName t.text
      let rest := t.text.drop key.length
      let value? := if rest.isEmpty then
        if (input? args key).any Spelling.exact then (input? keys key).filter (·.front == '`') else none
        else (assembled? (input? args key) (bound env key) (bound env rest)).map Prod.snd
      let some value := value? | continue
      out := out ++ substitute ((text.drop (pos-1)).take (t.column-pos)) env ++ value
      pos := t.endColumn
    return out ++ substitute (text.drop (pos-1)) env

private abbrev ColumnReader := ColumnPath → List String → ColumnScope

/-- Resolve aliases before an inner column can hide their spelling.
    Procedure families interpolate inputs first. Statement fragments
    prepare their private local keys at that same point. -/
private def statementRows (f : Frame.DeclarationFamily) (known : Captured)
    (loops : List Frame.Family) : Option ColumnReader := do
  let names := known.keys ++ loops.flatMap (·.names.toList)
  guard (names.any fun n => n.front == '{' || n.front == '`')
  let keys := Std.HashSet.ofList names
  let role := Frame.Family.roleKey
  guard (!Vive.allDistinct (keys.toList.map role) ||
    f.statements && loops.any fun l => l.names.any fun n => n.front == '`' && known.contains n)
  let raw := inputKeys f known
  let aliases := fun (visible : Keys) =>
    visible.fold (init := visible) fun words key _ =>
      let supply := fun (m : Keys) (n : String) =>
        let hole := "{" ++ n ++ "}"
        if visible.contains hole then m else
        let value? := (input? raw hole).bind fun k =>
          let mark := marker k
          let separate := f.statements && k.front == '`' && n != k && known.contains k
          if separate then some hole else
          (if known.contains mark then none else visible[mark]?) <|> visible[k]?
        -- Preserve the hole in Bits{T} when T can still be supplied.
        value?.elim m fun value => m.insert hole (if value.front == '{' then value else marker value)
      supply (supply words (Frame.Family.unbraced key)) (role key)
  -- When T and {T} are both authored keys, marking T as {T}
  -- would erase the distinction in a caller-supplied collection.
  let closed := privateColumns f
  let column := fun (same : ColumnPath) key =>
    -- A protected token can name a bare local without declaring another.
    if closed && key.front == '`' && !raw.contains key && raw.contains (role key) then role key else
    if key.front != '{' || same.any (fun ⟨col,field,_,_⟩ =>
        role key == role col && role field == role col && Frame.Family.bracedName field) then key
    else
      let hole := ((input? raw key).map marker).getD key
      -- A quoted input can name {k} without binding {`k`}.
      let separate := f.statements && hole != key && !key.contains '`' &&
        keys.contains (Frame.Family.unbraced hole)
      if known.contains hole || separate then key else hole
  let marks := known.map fun k _ =>
    if keys.contains (marker k) || keys.contains (marker (role k)) then k else marker k
  -- Keep the same scope for each possible assignment to these columns.
  let assign := fun same earlier =>
    indexColumns loops marks (column same) aliases same (earlier := earlier)
  let written := Thunk.mk fun _ => assign [] []
  return fun same earlier => if same.isEmpty && earlier.isEmpty then written.get else assign same earlier

/-- Calls in one scope share the same columns even when they consume
    different operands. Keep the lazy traversal outside the call loop. -/
@[noinline] private def statementScopes (f : Frame.DeclarationFamily) (known : Captured) (selectors : Thunk Scopes) :=
  selectors.map fun scopes => scopes.groups.map fun group => Thunk.mk fun _ => statementRows f known group.loops

private def pairedSlots (loops : List Frame.Family) (read? : Option ColumnReader)
    (pairs : ColumnPath) (earlier : List String) :=
  if let some read := read? then some (read pairs earlier)
  else if pairs.isEmpty && earlier.isEmpty && (loops.tail.isEmpty ||
      !loops.any (fun l => suppliedList l || l.rows.isEmpty || l.argument?.isSome)) then none
  else some (indexColumns loops {} id id pairs (earlier := earlier))

/-- A quoted component of a name can select a private column.
    Keep a whole quoted catalog and an explicit hole unchanged. -/
private def readPieces (known : Captured) (supplied : Links) (loops : List Frame.Family) (text : String) (env : Keys) :=
  if !text.contains '`' then substitute text env else Id.run do
    let names := loops.flatMap (·.names.toList)
    let read := fun (first k : String) =>
      if k.front == '{' then substitute k env else
      if k.front != '`' then k else
      -- A leading column selects the supplier. After a fixed prefix,
      -- the caller's quoted part can select another name in that file.
      if known.contains k then
        if (supplied[k]?).any (!·.argument) then substitute k env else
        if first == k && names.contains k then env.getD k (marker k) else marker k
      else
      let explicit := marker k
      if names.contains k && names.contains explicit && !known.contains explicit then
        env.getD explicit k
      else
      let root := marker (Frame.Family.roleKey k)
      let input := if known.contains (marker k) then marker k else if known.contains root then root else ""
      ((privatePiece? names input k).bind (env[·]?)).getD (substitute k env)
    return mapJoinedNames text read (substitute · env)

private def openColumn (l : Frame.Family) := l.argument?.isSome || l.rows.isEmpty

private def openColumnPieces (loops : List Frame.Family) (text : String) :=
  issuedPieces text (fun k => (loops.find? (·.names.contains k)).any openColumn) (fun _ => false)

/-- A selector and its operands must come from the same declaration row. -/
private def selectedRows (known : Captured) (loops : List Frame.Family)
    (slots? : Option ColumnScope) (row? : Option (String × String)) (values : List String)
    (emit : List String → α) (supplied : Links := {}) : Captured × Array α :=
  -- A nested list can supply part of a name. Bind its cells before
  -- inserting that part, even when no two columns share a spelling.
  let slots? := slots? <|>
    if loops.tail.isEmpty || !values.any composed then none else some (indexColumns loops {} id id)
  let (values,loops) := slots?.elim (values,loops) fun (words,indexed,_) =>
    -- A single-row scope has already replaced each slot by its
    -- cell. Inside a name, a cell supplied by an input stays open.
    let holes := Thunk.mk fun _ => words.fold (init := words) fun env key value =>
      let hole := marker key
      if (key == hole || !words.contains hole) && known.contains value && Frame.Family.inputName value then
        env.insert hole (marker value) else env
    let read := fun text => readPieces known supplied loops text (if indexed.isEmpty && composed text then holes.get else words)
    (values.map read,indexed)
  let values := if loops.any openColumn then values.map (openColumnPieces loops) else values
  let part := symbolicColumns (.pure known) loops
  let bind := fun (row : Option String × List String) env =>
    let argument := fun text => if composed text && !env.contains text then
      part text env else
      if slots?.isNone && text.contains '`' && !Identifier.valid (Frame.Family.roleKey text) true then
        readPieces known supplied loops text env else substitute text env
    (row.1.map (symbolic (.pure known) · env),row.2.map argument)
  let live := slots?.isNone || !loops.any (·.rows.size > 1) || values.any (rowReads loops)
  let (scope,rows) := loopRows bind (.pure known) (if live then loops else []) (row?.map (·.1),values)
  -- A caller can replace a default collection. Preserve the authored
  -- spelling for any column still open in that branch.
  let pending := slots?.elim ({} : Keys) fun (_,_,names) => names.filter fun slot _ => scope.get.contains slot
  let supplied := pending.fold (init := scope.get) fun env k name =>
    let env := (env.erase k).insert name none
    if name.front != '`' then env else
    let hole := marker (Frame.Family.roleKey name)
    -- The quoted column also offered a plain hole before the open row.
    if env.contains hole || !(slots?.any fun (words,_,_) => words[hole]? == some hole) then env else
    (argument? known hole).elim env fun a => env.insert hole (some a)
  let holes := Thunk.mk fun _ => pending.map fun _ k =>
    let hole := marker k
    if !known.contains hole then hole else
    if k.front == '`' then marker (Source.memberName k) else k
  let restore := fun text => (pending[text]?).getD (substitute text holes.get)
  let selected := row?.map (·.2)
  (supplied,rows.filterMap fun (name,words) =>
    if name == selected then some (emit (if pending.isEmpty then words else words.map restore)) else none)

private def operandRows (known : Captured) (loops : List Frame.Family) (call : NestedUse)
    (slots? : Option ColumnScope) (holes : List String) : Captured × Array (List Operand × List String) :=
  let args := call.operands
  if loops.isEmpty || slots?.isNone && holes.isEmpty && !bindRows call loops then (known,#[(args,holes)]) else
  let values := args.map fun a => if omitted a then "" else operandText a
  selectedRows known loops slots? call.row? (holes ++ values) fun words =>
    let batch := args.zipWith (fun a text => if omitted a then a else {a with text}) (words.drop holes.length)
    (batch,words.take holes.length)

/-- When the helper comes from the client, review a catalog and its
    member together. Separate expressions can choose independently. -/
private def operandGroups (source : String) (separate : Bool) (spelled := false)
    (indexed := false) : List (Array String) := Id.run do
  -- Keep adjacent quoted pieces in the same selector. The row binder
  -- still needs the quotes when it chooses between exact spellings.
  let raw := codeTokens ("",1) source
  let ts := if spelled then rejoinedTokens source raw true else Frame.rowTemplate raw
  -- The closing brace cannot stand for the entire catalog before ::.
  let ts := if !spelled || !Frame.Logical.CodeScope.Formula.present ts then ts else
    computedSuffixes ts fun i stop =>
      some (String.join ((ts.extract (i-1) (stop+1)).toList.map (·.text)))
  let mut groups := []
  let mut group := #[]
  for i in [:ts.size] do
    let key := ts[i]!.text
    if ["::","."].contains key then
      if spelled then group := group.push key
      continue
    let member := i > 0 && ["::","."].contains ts[i-1]!.text
    if separate && !member && !group.isEmpty then
      let operand := if indexed && indexedAt ts (i-group.size) i then group.push "[]" else group
      groups := operand :: groups
      group := #[]
    if spelled || key.contains '{' || !member && Identifier.valid (Frame.Family.roleKey key) true then
      group := group.push key
  return (if group.isEmpty then groups else group :: groups).reverse

private def operandNames (text : String) : Array String :=
  if Identifier.valid (Frame.Family.roleKey text) true then #[text] else
    (operandGroups text false).headD #[]

private def relevantNames (f : Frame.DeclarationFamily) (loops : List Frame.Family) (call : NestedUse) :=
  let only? := match loops with
    | [l] => if l.names.size == 1 then l.names[0]? else none
    | _ => none
  let uses := Thunk.mk fun _ => usedInputs call.operands
  let relevant := fun p =>
    if omitted p then false else
    let text := operandText p
    !only?.any (· == text) && (!p.input.captured ||
      (!f.parameters.any (fun a => a.input.captured && a.key == text) && uses.get.contains p.key))
  if !call.operands.any relevant then [] else
  call.operands.map fun p => if relevant p then operandNames (operandText p) else #[]

/-- A caller input matching a private column can also name the
    earlier helper. The two choices must agree. -/
private def namesHelper (call : NestedUse) (name column : String) :=
  if !call.target.contains '{' then true else
  let helper := bound (({} : Keys).insert name (Frame.Family.roleKey column)) call.target
  helper == call.target || (choices (Source.labelPath helper) fun _ => #[call.name]).contains call.name

/-- A column binds its written name and any unclaimed hole for that
    name. A separate, closed input keeps its earlier value. -/
private def anchoredOperand (known : Captured) (links : Thunk Links) (n column : String) : Bool :=
  n != column && (n != marker column || known.contains n) &&
  (argument? known n).any (fun a => a.literal && a.spelling?.all (·.exact) && a.text.front != '{') &&
  !(input? links.get n).any (·.argument)

/-- The closest copy in a chain of defaults takes precedence over
    an earlier input, even when the latter names an inner column. -/
private def followedColumn? (links : Thunk Links) (loops : List Frame.Family) (name : String) : Option String := do
  let earlier ← (input? links.get name).bind (·.follows?)
  let binds := fun key => loops.any (·.names.contains key)
  -- A declared protected input is separate from the bare column.
  if binds name || !links.get.contains name && binds (Frame.Family.unbraced name) then return name
  return (earlier.find? binds).getD name

/-- A quoted input can also supply its unquoted hole. -/
private def followedColumns (links : Thunk Links) (loops : List Frame.Family) : ColumnPath :=
  if loops.isEmpty then [] else
  let names := links.get.keys.flatMap fun k =>
    if k.front == '`' then [k,marker (Frame.Family.roleKey k)] else [k]
  names.filterMap fun key => do
    let column ← followedColumn? links loops key
    guard (column != key)
    return {column,operand := key}

/-- If a syntax operand names a column, the caller can give it
    the same spelling as another operand or a lexical catalog. -/
private def matchingColumns (f : Frame.DeclarationFamily) (known : Captured) (links : Thunk Links)
    (inputs : Thunk Keys) (loops : List Frame.Family)
    (words : Thunk (List (Array String))) (requirements : List (Array String) → List (List String))
    (call? : Option NestedUse) (members : MemberPath := []) (aliases : Keys := {})
    (outerSlots : Captured := {}) :
    Array ColumnPath × Thunk (List (List String)) × List String := Id.run do
  let role := Frame.Family.roleKey
  -- Worker columns keep their written names. A caller can also
  -- supply a braced column's spelling to a statement fragment.
  let named := fun k => Frame.Family.bracedName k || !f.statements && Identifier.valid (role k) true
  let lexical := Thunk.mk fun _ => inputKeys f known
  let keys := if call?.any (·.enclosing?.isSome) then lexical else inputs
  let literal := fun k => named k || composed k && !f.locals.keys.contains (k.takeWhile (· != '{'))
  if !loops.any (fun l => l.names.any fun n => literal n || (input? keys.get n).isSome) || words.get.isEmpty then
    return (#[[]],words.map requirements,[])
  let words := words.get
  let syntax_ := keys.get
  -- Substitution preserves the caller's private slot even when the
  -- same letters name a formal, a column or a literal in this file.
  let spellings := if !f.statements then [] else known.toList.filterMap fun (input,arg?) => do
    let a ← arg?
    guard (syntax_.contains input)
    let name := role (a.privateColumn?.getD a.text)
    guard (Identifier.valid name true && (a.privateColumn?.isSome || name != a.text))
    return (role input,name)
  -- A caller can supply the name of a hole that no local input
  -- spells. Read its written key before selecting the earlier row.
  let parts := fun (xs : Array String) => if !xs.any composed then xs else xs.flatMap fun n => Id.run do
    unless composed n do return #[n]
    let ts := codeTokens f.definitionId n
    let mut keys := #[]
    for i in [:ts.size] do
      if Frame.Template.hole ts i then
        keys := keys.push (marker ts[i+1]!.text)
    return keys
  let mut embedded := Thunk.mk fun _ => words.foldl (fun out xs => out ++ parts (xs.filter composed)) #[]
  let words := words.map parts
  let joint := Thunk.mk fun _ => requirements words
  let mut operands := words.foldl (· ++ ·) #[]
  let mut selectors : Array (String × List String × Bool) := #[]
  let varies := fun k => (links.get[k]?).any (·.argument)
  -- Count only written operands. The extra markers used to read
  -- their members do not introduce independent choices.
  let original := call?.elim words fun c => words.take c.operands.length
  let shared := if !f.statements || syntax_.isEmpty then {} else
    let columns := loops.flatMap fun l => l.names.toList.map role
    let spellings := (original.flatMap Array.toList).eraseDups.map role
    let public_ := syntax_.fold (init := ({} : Std.HashMap String Bool)) fun names k _ =>
      let root := role k
      if varies k && columns.contains root then names.insert root (spellings.count root > 1) else names
    if loops.tail.isEmpty || !spellings.any public_.contains then public_ else
      spellings.foldl (init := public_) fun names k =>
        if columns.contains k then names.insertIfNew k (spellings.count k > 1) else names
  let collides := !loops.tail.isEmpty && shared.size > 1
  let earlier := if !collides then [] else
    let names := loops.dropLast.flatMap fun l => l.rows.toList.flatMap fun r =>
      r.toList.flatMap fun cell => (parts (operandNames cell)).toList.map role
    names.eraseDups.filter shared.contains
  let distinct := fun k => shared.getD k false || earlier.contains k
  let exchange := collides && syntax_.size > 1
  -- Two syntax inputs can exchange spellings. A helper's explicit
  -- slot then reads that exact argument, even if the marker differs.
  let explicit := Thunk.mk fun _ => if syntax_.size < 2 then [] else call?.elim [] fun c =>
    (c.operands.filter fun p => Frame.Family.bracedName p.key && !omitted p).map operandText
  let value := fun k => (argument? known k).elim k (·.text)
  let mut fixed := []
  let mut varying : ColumnGroups := #[]
  -- A copied name can couple two columns even when each also
  -- matches a different operand. Project independent slots here.
  let independent := Thunk.mk fun _ =>
    !loops.any (fun l => l.names.any fun k => (input? links.get k).any (·.applied))
  let nearest := Thunk.mk fun _ =>
    loops.reverse.zipIdx.foldl (init := ({} : Std.HashMap String (String × Nat))) fun m (l,i) =>
      l.names.foldl (fun env k => env.insert k (k,i)) m
  let private_ := nearest.map fun names => names.filter fun k _ => k.front != '{' && !syntax_.contains k
  let tied := if aliases.isEmpty then {} else
    let columns := loops.flatMap fun l => l.names.toList.map role
    let values := aliases.toList.filterMap fun (k,v) => if columns.contains (role k) then some (role v) else none
    aliases.fold (init := ({} : Keys)) fun env k name =>
      let v := role name
      if columns.contains v || values.count v > 1 ||
          columns.contains (role k) && words.any (·.any (fun n => role n == v)) then
        env.insert (role k) v else env
  let mut outer := loops
  for l in loops do
    outer := outer.tail
    let mut active := false
    for column in l.names do
      let root := role column
      -- Two explicit columns keep their authored holes even if the
      -- caller supplies the same spelling for both.
      let used := if shared.size < 2 || column.front != '{' then operands else operands.filter fun n =>
        n.front != '{' || role n == root || !loops.any (·.names.contains n)
      -- Equal supplied names can share a column or retain their own slot.
      if !tied.isEmpty then
        let x := tied.getD root root
        for n in used do
          let other := role n
          let y := tied.getD other other
          let needed := tied.contains other || words.any (·.contains n)
          -- A bare local can match its spelling, but a differently
          -- spelled input with the same role does not rename it.
          if needed && (x == other || (x == y || root == y) &&
              (n != other || aliases.contains n || !loops.any (·.names.contains n))) then
            -- Bare inputs interpolated as the same fresh name choose a
            -- column together. A lexical namesake can choose separately.
            let fresh := aliases[other]? == some y && n == marker other &&
              !loops.any (fun l => l.names.any (fun k => role k == y))
            let label := if fresh then marker y else n
            varying := addColumn varying {column,operand := n,depth? := some outer.length} label
      -- Interpolation can remove protection from a forwarded name.
      -- The helper can then read another spelling of the same column.
      if members.any (fun (m,_) => role m == root && m.front == '`' && column != m) then
        varying := addColumn varying {column,operand := marker root,depth? := some outer.length}
      -- An earlier input can give its hole the name of a separate
      -- slot. Inside a longer name that slot can refer to its bare
      -- private binder. Keep both choices with the row that owns them.
      if f.statements && Frame.Family.bracedName column then
        let earlier? := (l :: outer).findSome? fun r => r.names.find? fun k =>
          varies k && role k == root && marker k != column
        if let some k := earlier? then
          if let some (bare,i) := input? private_.get column then
            if k.front != '{' && used.contains (marker k) then
              varying := addColumn varying {column,operand := marker k}
            if embedded.get.contains column then
              varying := addColumn varying {column := bare,operand := column,depth? := some i}
      let key? := input? syntax_ column
      -- A differently spelled argument can keep its own slot or
      -- select the matching column. Keep each row's depth.
      let peers := spellings.filterMap fun (input,caller) =>
        if root == input then some caller else if root == caller then some input else none
      let rebound := fun n =>
        if peers.isEmpty || anchoredOperand known links n column then false else
        if root == role n then
          -- A fixed argument has separate bare and explicit slots. The
          -- bare column cannot issue a hole already bound in its own row.
          let fixed := key? == some column && !varies column
          n == column || (!l.names.contains n &&
            !(fixed && column == root && n.front == '`' && !known.contains n) &&
            !(fixed && n == marker column && loops.any (·.names.contains n)))
        else peers.contains (role n)
      if !peers.isEmpty then
        for n in used do
          if n != column && rebound n then
            varying := addColumn varying {column,operand := n,depth? := some outer.length}
      -- Public inputs can give two rows the same or exchanged
      -- spellings. A protected reference still selects a cell in
      -- its owning row, even when the later row reuses its name.
      -- A caller can give two versions of a name distinct identities.
      -- Its forwarded spelling may then select either cell.
      let group? := if f.statements && hasPeer l column root then
        f.parameters.find? (fun p => !p.input.captured && role p.key == root) else none
      -- A marked caller can reach the protected hole through the bare
      -- spelling when another row binds the quoted name itself.
      if !outer.isEmpty && shared.contains root && column.contains '`' then
        let bare := marker root
        let quoted := Frame.Family.unbraced column
        let other := if column == quoted then marker quoted else quoted
        if varies quoted && outer.any (·.names.contains other) && original.any (·.contains bare) then
          varying := addColumn varying {column,operand := bare,depth? := some outer.length}
        -- A quoted input opens the implicit hole at the first column
        -- with that name, even if the same protected input reopens it.
        if column != quoted && varies column && used.contains bare then
          let first? := outer.reverse.zipIdx.find? fun (g,_) => g.names.any (fun n => role n == root)
          if let some (first,i) := first? then
            if first.names.contains column then
              varying := addColumn varying {column,operand := bare,depth? := some i}
      -- A forwarded input can give a braced column a bare name.
      if call?.isSome && key?.any (fun k => k.front != '{' &&
          (column.front != '{' || !l.names.contains k) &&
          (links.get[k]?).any (fun a => a.argument && Frame.Family.bracedName a.text)) then
        for n in used do
          let named := column.front == '{' && n.front != '{' && !known.contains n
          let selected := column.front != '{' && n.front == '{' && role n == root && !l.names.contains n
          if named || selected then varying := addColumn varying {column,operand := n,depth? := some outer.length}
      if group?.isSome || shared.contains root && (distinct root || collides) then
        let open_ := key?.any varies
        for n in used do
          let other := role n
          let joint := distinct other
          let pick := if other == root then
            let peer := group?.any fun input =>
              let name := Frame.Family.unbraced n
              let slot := marker name
              let bound :=
                if l.names.contains n then n else
                if l.names.contains name then name else
                if l.names.contains slot && input.key != slot then slot else
                if name == input.key then marker root else root
              bound == column || column.front != '{' && l.names.contains name && input.key == name && varies name
            peer || column != n && (joint || exchange && !earlier.isEmpty && n.front == '`') || explicit.get.contains n
          else shared.contains other && !l.names.any (fun k => role k == other) &&
            (joint || open_ || exchange && earlier.contains root || (input? syntax_ n).any varies || explicit.get.contains n)
          if pick then
            varying := addColumn varying {column,operand := n,depth? := some outer.length}
              (if joint then n else marker other)
      -- A protected hole has its own binding. An implicit bare
      -- hole in an operand still reads the nearest bare column.
      if call?.isSome && !loops.tail.isEmpty && group?.isNone && key?.isNone && column.front != '{' then
        let protected_ := marker ("`" ++ root ++ "`")
        let implicit_ := marker root
        if (known[protected_]?).join.any (·.text == root) &&
            call?.any (fun c => c.operands.any (fun p => !omitted p && operandText p == implicit_)) &&
            loops.any (·.names.contains protected_) && !loops.any (·.names.contains implicit_) then
          fixed := {column,operand := implicit_,depth? := some outer.length} :: fixed
      if key?.isNone && !literal column then continue
      -- A caller spelling the explicit hole of an earlier private
      -- column reaches that column before this binder is introduced.
      if f.statements && Frame.Family.bracedName column then
        let bare := Frame.Family.unbraced column
        if key?.all (fun k => k != column && k != bare) && outer.any (·.names.contains bare) then continue
      let key := key?.getD column
      let pattern := if key?.isSome then value key else bindLiterals known column
      let braced := column.front == '{' && key.front != '{'
      for n in used do
        let name := (input? (if braced then lexical.get else syntax_) n).getD n
        let peer := name == key && n.front == '{' && varies key &&
          (column.front == '{' && key.front != '`' && n != column || column.front == '`' && n != marker column)
        if name == key && !peer then
          -- Another spelling of this column can hide the explicit
          -- slot. Overriding the input may expose its bare column.
          if varies key && Frame.Family.bracedName n && column.front != '{' &&
              loops.any (fun m => m.names.any fun k => k != column && role k == root) &&
              !outer.any (fun m => m.names.any fun k => k.front == '{' && role k == root) &&
              call?.all (namesHelper · key column) then
            varying := addColumn varying {column,operand := n}
          continue
        -- A list supplies cells. A copied hole keeps its earlier value.
        let input := input? links.get name
        if f.statements && input.any
            (fun a => a.text.front == '[' || a.applied && a.follows? == some []) then continue
        let supplied := syntax_.contains name
        -- A numeric slot already selected by the resolver is an
        -- address, so it cannot also introduce a matching name.
        if !supplied && key?.isNone && (!composed column || root.toNat?.isSome) then continue
        let overlap := key?.isSome && varies key && n.front == '{' &&
          (role key == role n || !supplied && outer.any (·.names.contains n) &&
            call?.all (fun c => c.operands.any (fun p => ((operandText p).splitOn n).length > 1)))
        if !supplied && !overlap && (f.locals.keys.contains name || known.contains name ||
            loops.any (·.names.contains name)) then continue
        -- A caller can give the column the name of a literal operand.
        -- The literal can keep its first protected binding while
        -- the supplied hole selects the most recent row.
        let declared := key == column && key.front == '{'
        let quoted := n.front == '`' && !known.contains n
        if f.statements && varies key && !hasPeer l column root &&
            (quoted || key == marker n || declared && key.startsWith "{`" && n == marker root) then
          let held := quoted && declared && !known.contains (role n) && outer.any (·.names.contains (role n))
          let first := declared && !outer.any (·.names.contains column)
          let latest := (nearest.get[column]?).any (·.2 == outer.length)
          let marked := !braced && (!declared || first || n.front == '{')
          if !held && (first || latest) && call?.any (fun c => c.operands.any fun p =>
              !omitted p && (marked || p.key.front != '{') && operandText p == n) then
            active := true
            varying := addColumn varying {column,operand := n,depth? := some outer.length}
        -- An open input can supply another column's hole. Preserve the
        -- chosen row even if both spellings resolve to the same input.
        -- A bare input can name an independent protected hole when
        -- neither bare spelling binds it and the row keeps distinct slots.
        if peer || call?.isSome && column.front == '{' &&
            (braced || name.front == '`' ||
              supplied && key?.isNone && n == root && name == n &&
                !l.names.contains (marker n) && (Frame.Family.explicit? nearest.get n).isNone &&
                (nearest.get[column]?).any (·.2 == outer.length)) && varies name then
          active := true
          varying := addColumn varying {column,operand := n,depth? := some outer.length}
          continue
        if braced && (n.front != '{' || supplied && name.front == '{') then
          -- A caller can supply a hole as another input's whole spelling.
          if f.statements && supplied && varies name && !loops.any (·.names.contains n) then
            varying := addColumn varying {column,operand := n}
          continue
        let exact := key?.isNone && (f.statements || Frame.Family.bracedName column) && root == role n
        -- Two public spellings can select an earlier binding of a repeated
        -- column. Keep the issuing row with each possible match.
        let depth? := if f.statements && supplied && column.front != '{' && varies key && varies name then
          some outer.length else none
        let pair : ColumnMatch := {column,depth?,operand := if braced || exact || overlap then n else name}
        if key?.isNone && named column && varies name && !call?.all (namesHelper · name column) then continue
        -- An exact hole in the call reads the named column. A hole
        -- added to review another spelling can still read its lexical name.
        let alias := rebound n
        let term := if supplied then value name else Frame.Family.unbraced name
        let slot := alias && (if supplied then Frame.Family.bracedName term && term == column else
          Frame.Family.bracedName n && role pattern == role n &&
            !(argument? known key).any (·.privateColumn? == some n))
        let direct := slot &&
          (f.statements && supplied && key?.isNone && !varies name ||
           call?.any fun c => c.operands.any fun p => !omitted p && operandText p == n)
        -- Rebinding a column keeps its original supplied name
        -- attached to the first cell. Its hole reads the new cell.
        let first? := if f.statements && column == key && key?.isSome && key.front != '`' &&
            !supplied && n.front != '{' && (n.front != '`' || (links.get[key]?).any (·.text.front == '{')) then
            outer.reverse.findIdx? (·.names.contains column) else none
        -- A written hole can follow a quoted input's earlier
        -- column without rebinding the quote itself.
        let quotedHole := name.front == '`' && n.front == '{'
        if f.statements && !braced && key? == some column && input.any (·.applied) &&
            (!quotedHole || n == marker name) &&
            followedColumn? links loops name == some column then
          active := true
          fixed := pair :: fixed
          continue
        let open_ := varies key || varies name || alias && !direct && !(pattern == term && first?.isSome)
        let mayVary := open_ || key?.isNone && composed column && pattern.contains '{' &&
          (choices pattern fun _ => #[term]).contains term
        if !mayVary && !direct && pattern != term then continue
        if !mayVary && f.statements && supplied && loops.any (·.names.contains n) then continue
        if !open_ && f.statements && anchoredOperand known links n column &&
            (key?.isNone || followedColumn? links loops n != some column) then continue
        active := true
        if mayVary then
          if first?.isSome then varying := addColumn varying {pair with depth? := first?}
          -- Reusing a bare column leaves the enclosing call's
          -- separately bound hole in place.
          let keepsHole := !supplied && outerSlots.contains n && key? == some column &&
            n == marker term && outer.any (·.names.contains term) &&
            independent.get
          let pair := if keepsHole then {pair with operand := term,keepsHole} else pair
          varying := addColumn varying pair (if varies name then marker name else term)
        else
          -- A later bare column does not replace the named slot.
          let exact := braced && role n != root && n == marker term
          -- A whole input keeps its spelling beside an exact outer hole.
          -- A marker added for review cannot rebind an active column.
          if pair.operand != n && loops.any (·.names.contains pair.operand) &&
              !call?.any (fun c => c.operands.any (fun p => !omitted p && operandText p == n)) then continue
          let copied := quotedHole && followedColumn? links loops n == some column
          -- A default that filled this hole can pass the resulting
          -- name through aliases beside a caller's marked slot.
          let operand := if !supplied && outerSlots.contains n && pattern == term &&
              key?.any (fun k => k == column || (links.get[k]?).any (fun a =>
                a.interpolation == .defaulted && a.text == pattern && (argument? known k).all (·.privateColumn?.isNone)))
            then term else if copied then n else pair.operand
          fixed := {pair with operand,depth? := if exact then some outer.length else first?} :: fixed
    -- A later column can also read a matching name in its selector.
    let selected := fun n => rowReads [l] n || l.names.any (fun k => role k == role n)
    if !outer.isEmpty && (active || operands.any selected) then
      for row in l.rows do
        for column in l.names, cell in row do
          -- An assigned tuple slot can be an internal key such as
          -- {1}. Its own earlier selector still supplies the cell.
          let names := operandNames cell
          let keys := if outer.any (·.names.contains cell) then #[cell] else parts names
          operands := operands ++ keys
          selectors := selectors.push (role column,keys.toList.map role,names.any (fun k => k.contains '{' || syntax_.contains k))
          if names.any composed then
            let more := if names.all composed then keys else parts (names.filter composed)
            embedded := .pure (embedded.get ++ more)
  -- A later row can keep the supplied name as well as its selected cell.
  let earlier := if tied.isEmpty then earlier else
    let cells := loops.dropLast.flatMap fun l => l.rows.toList.flatMap fun row => row.toList.map role
    (earlier ++ cells.filter (fun k => tied.contains k || tied.values.contains k)).eraseDups
  -- Include the fixed names in every caller choice.
  if varying.isEmpty then return (#[fixed],joint,earlier)
  -- A selector can require an earlier column. Follow each input's
  -- own cells from the innermost row outwards.
  let joint := if selectors.isEmpty then joint else joint.map fun groups => groups.map fun inputs =>
    selectors.foldl (init := inputs) fun names (column,keys,dependent) =>
      if names.contains column || dependent && varying.any (fun (id,ps) =>
          role id.column == column && ps.any (fun p => names.contains (role p.operand)))
      then keys ++ names else names
  if varying.size == 1 then return (#[fixed,varying[0]!.2 ++ fixed],joint,earlier)
  let groups := joint.get
  let connected := fun (path : ColumnPath) =>
    let keys := path.map fun p => role p.operand
    groups.any (fun names => keys.all names.contains)
  -- A single written operand can also have a separate marker for
  -- interpolation. Those two spellings choose one supplier. Two
  -- explicit operands can instead read different cells of a tuple.
  let mut changes : Array ColumnPath := #[]
  for (signature,pairs) in varying do
    let root := role pairs.head!.operand
    let common := collides && shared.contains root
    let single := common && !distinct root
    let together := changes.filter fun path =>
      path.all (fun p =>
        let name := role p.operand
        if single && name == root then false else
        (p.column != signature.column || common && shared.contains name || !tied.isEmpty && name != root) &&
        pairs.all (·.operand != p.operand)) && connected (pairs ++ path)
    changes := changes.push pairs ++ together.map (pairs ++ ·)
  return (#[fixed] ++ changes.map (· ++ fixed),.pure groups,earlier)

private def memberBody (f : Frame.DeclarationFamily) (b : Review) (known : Captured) (project? : Option Projection) : Reads :=
  let scopes := scopedSelectors {f with statements := false} b known (placeholders f) project?
  {patterns := #[(0,projectedText f.body)],scopes := scopes.get}

private def linkBindings (values : Links) :=
  values.fold (init := ({} : Frame.Substitution.Bindings)) fun env key a =>
    if key == a.text then env else
    let env := env.insert key a.text
    if !a.argument || !Frame.Family.inputName (Frame.Family.unbraced a.text) then env else
    let target := marker a.text
    let env := env.insert (marker key) target
    -- Inside {name}, a quoted syntax input can supply the same open
    -- operand. A separate braced or bare input takes precedence.
    if key.front != '`' then env else
    let name := Source.memberName key
    let slot := marker name
    if values.contains slot || values.contains name then env else env.insert slot target

private def layoutLinks (values : Links) :=
  values.filter fun _ a => !a.layouts.isEmpty

private def publicLinks (values : Links) :=
  values.filterMap fun key a => if a.argument then some key else none

private def syntaxKeys (f : Frame.DeclarationFamily) : Keys :=
  f.parameters.foldl (init := {}) fun env p =>
    if p.input.captured then env else env.insert p.key p.key

private def Link.copied (link : Link) (text : String) : List String :=
  if Frame.Family.bracedName text then [] else text :: link.follows?.getD []

private def argumentLinks (f : Frame.DeclarationFamily) : Links :=
  f.parameters.foldl (init := ({} : Links)) fun links p =>
    let follows? := if p.input.captured then none else p.default?.bind fun text =>
      (input? links text).map (·.copied text)
    let kind := publicSupply p.input
    let static? := if kind == .constant then some f.definitionId else
      p.default?.bind fun word => (input? links word).bind Link.static?
    links.insert p.key {text := p.key,kind,static?,follows?}

/-- Only the first row to supply an unbound segment owns it. -/
private def OperandScope.acquires (o : OperandScope) (text key : String) :=
  key.front == '{' && (input? o.early key).isNone && (text.splitOn key).length > 1

/-- Read the cells before bound names and prices replace them. -/
private def writtenCells? (group : TemplateDeclarations.Scope) (home : Origin) (text : String) :
    Option (Array (Array String) × Nat) := do
  let loop ← group.loops.head?
  let values ← group.rows?
  let width := (← values[0]?).size
  let tokens := Frame.rowTemplate (codeTokens home text)
  let source ← TemplateDeclarations.literalRows width {path := home.1,tokens}
  let aliases := group.aliases?.getD #[]
  let ordinal := loop.names.size - width - aliases.size
  let source := if aliases.isEmpty then source else source.mapIdx fun i cells =>
    cells ++ aliases.map fun j => if j < ordinal then loop.rows[i]![j]! else cells[j-ordinal]!
  return (source,ordinal)

/-- The same written collection supplies roles and type operands. -/
private def mixedCells? (group : TemplateDeclarations.Scope) (tuples : Array OperandScope)
    (i : Nat) (text : String) (reader : Origin) (known : Captured) (forwarded := false)
    (openDefault := false) : Option (OperandScope × Array (Array String) × Nat) := do
  let o ← tuples[i]?
  guard (text.front == '[' && (!openDefault || o.inDefault))
  let home := o.family.definitionId
  let mut acquired := false
  let mut o := o
  if text.contains '{' then
    for loop in group.loops.tail do
      for key in loop.names, j in [:loop.names.size] do
        unless o.acquires text key do continue
        let a := if loop.rows.size == 1 then slotValue reader known loop.rows[0]![j]!
          else {site := reader,text := key}
        o := {o with early := o.early.insert key (some a)}
        acquired := true
  -- A captured word can change a written cell only through an input
  -- the collection reads. Other words can still filter the resulting row.
  let used := Thunk.mk fun _ => mentions (staticKeys (inputKeys o.family o.early)) {} text
  guard (if openDefault then o.early.values.any fun a => a.any (!·.literal)
    else acquired || forwarded && reader.1 != home.1 ||
      o.early.toList.any fun (key,a) => a.any fun k =>
        k.site != home || k.openWord && used.get.contains key)
  let (source,ordinal) ← writtenCells? group home text
  return (o,source,ordinal)

/-- Innermost column scopes first, in the same order as a site's loops. -/
private def loopScopes (scopes : Scopes) (site : Nat) : List TemplateDeclarations.Scope := Id.run do
  let mut groups := []
  let mut i := site
  for _ in [:site] do
    if i == 0 then break
    let g := scopes.groups[i]!
    i := g.parent
    if g.loops.length != scopes.groups[i]!.loops.length then groups := g :: groups
  return groups.reverse

/-- A whole syntax cell can relay a caller input under another name. -/
private def OperandScope.callerWord? (o : OperandScope) (k : String) : Option String := do
  let a ← input? o.links.get k
  guard (a.argument && a.static?.isNone && Frame.Family.inputName (Frame.Family.unbraced a.text))
  return marker a.text

/-- Resolve each piece against its own column. A same-spelled inner
    binding can hide the value or index of an outer interval. -/
private def Review.withIntervals (b : Review) (f : Frame.DeclarationFamily) (scopes : Thunk Scopes)
    (line : Nat) (loops : List Frame.Family) : Review :=
  if !loops.any (·.rows.isEmpty) then b else
  let columns := scopes.map fun s => Id.run do
    let mut keys : Std.HashMap String (String × TemplateDeclarations.Scope × Bool) := {}
    for g in (loopScopes s (s.sites[line]?.getD 0)).reverse do
      let some l := g.loops.head? | continue
      let names := l.names
      let aliases := g.aliases?.getD #[]
      let width := names.size - aliases.size
      for name in names, j in [:names.size] do
        let slot := if j < width then j else aliases[j-width]!
        keys := keys.insert name (name,g,width == 2 && slot == 0)
    for j in s.inputColumns f line [] do
      let some (_,word,_) := (s.words.getD (s.sites[j]?.getD 0) []).find? (·.1 == j) | continue
      keys := keys.filter fun name (_,g,_) =>
        j < g.site || Frame.Family.roleKey name != Frame.Family.roleKey word
    return keys
  let origin := fun key => if b.syntaxInput key then none else do
    let found ← input? columns.get key
    let slot := marker found.1
    guard (slot == key || !b.syntaxInput slot)
    return (columns.get.getD slot found).2
  let arm : Thunk (Option (Nat × (Array String → Array String → Bool))) := Core.deferredIndex fun _ => do
    let s := scopes.get
    let (branch,yes) ← s.arm? (s.sites[line]?.getD 0)
    guard (!s.words.contains branch.parent)
    let g := s.groups[branch.parent]!
    let (_, .ok ts) := f.selector branch.site | none
    let (env,test) := guardChoice f.file g (placeholders f).get (Frame.rowTemplate ts)
    return (g.site,fun names cells => test (Frame.Substitution.addColumns env names cells) != some (!yes))
  let rule := fun key => do
    let (g,index) ← origin key
    let l ← g.loops.head?
    guard l.rows.isEmpty
    -- In a written interval the caller can supply either endpoint.
    -- Its value and index still differ by the lower bound.
    let (base,hi) ← (g.bounds?.get.map fun (a,b) => (some a,some b)) <|> do
      let text := (input? b.supplied g.dependency).elim g.dependency (·.text)
      let [start,limit] := text.splitOn ".." | none
      guard (!limit.isEmpty)
      let lo := if start.isEmpty then some 0 else start.toNat?
      let hi := if limit.front == '=' then (limit.drop 1).toNat?.map (·+1) else limit.toNat?
      return (lo,hi)
    let allow := fun (lo k : Nat) => arm.get.all fun (site,test) =>
      if site != g.site then true else
      let aliases := g.aliases?.getD #[]
      let value := toString k
      let cells := if l.names.size - aliases.size == 1 then #[value] else #[toString (k-lo),value]
      test l.names (cells ++ aliases.map (cells[·]!))
    return fun (earlier : List (String × String)) (text : String) => text.toNat?.any fun n =>
      if text.front == '0' && text != "0" then false else
      let lo? := base <|> earlier.findSome? fun (slot,word) => do
        let (other,rank) ← origin slot
        guard (other.site == g.site && index != rank)
        let m ← word.toNat?
        return if index then m-n else n-m
      if let some lo := lo? then
        let k := if index then lo+n else n
        lo ≤ k && hi.all (k < ·) && allow lo k &&
          earlier.all fun (slot,word) => (origin slot).all fun (other,rank) =>
            other.site != g.site || word == toString (if rank then k-lo else k)
      else
        hi.all (n < ·) && earlier.all fun (slot,word) => (origin slot).all fun (other,_) =>
          other.site != g.site || word == text
  {b with interval? := some rule}

/-- Keep the supplier of each written cell, even when two cells
    become the same word after substitution. -/
private def suppliedSites? (group : TemplateDeclarations.Scope) (links : Thunk Links)
    (tuples : Array OperandScope) (reader : Origin) (known : Captured) (unbound := false) : Option (Array (Thunk CellSource)) := do
  let link ← input? links.get group.dependency
  let (i,text) ← link.tuple?
  let (o,source,ordinal) ← if !unbound then mixedCells? group tuples i text reader known else do
    let o ← tuples[i]?
    guard (text.front == '[')
    let (rows,ordinal) ← writtenCells? group o.family.definitionId text
    guard (rows.any fun row => row.any fun k => (o.callerWord? k).isSome)
    pure (o,rows,ordinal)
  let home := o.family.definitionId
  let loop ← group.loops.head?
  return loop.names.mapIdx fun j _ => Core.deferredIndex fun _ => Id.run do
    if j < ordinal then return {home}
    let mut sites := #[]
    let mut words := #[]
    let mut caller := #[]
    for fields in source, r in [:source.size] do
      let raw := fields[j-ordinal]!
      let role? := catalogName home o.early raw
      sites := sites.push (role?.elim home (·.site))
      if let some name := o.callerWord? raw then
        caller := caller.push (r,name)
        continue
      if let some a := role? then
        if a.openWord && !a.literal && Frame.Family.bracedName a.text then
          words := words.push (r,a)
        else if !a.text.contains '{' then
          words := words.push (r,{a with literal := true})
    if caller.isEmpty && words.all (·.2.literal) then words := #[]
    let inputs := if !link.argument then #[] else
      source.map fun fields => do
        let input ← input? o.route.get fields[j-ordinal]!
        guard (input.kind == .caller)
        return marker (Frame.Family.unbraced input.text)
    let first := sites[0]?.getD home
    return if sites.all (· == first) then {home := first,words,caller,inputs} else {home,varying := sites,words,caller,inputs}

/-- A separately marked or quoted column wins over its bare alias. -/
private def columnMatch? (word : String) (first : (String → Bool) → Option α) : Option α :=
  let lookup := fun (name : String → String) => first (fun k => name k == name word)
  lookup id <|> lookup Frame.Family.unbraced <|> lookup Frame.Family.roleKey

/-- An inner alias can share a name with an exact column in an outer row. -/
private def columnIndex? (word : String) (loop : Frame.Family) (outer : List Frame.Family) : Option Nat := do
  let j ← columnMatch? word (fun test => loop.names.findIdx? test)
  guard (loop.names[j]! == word || !outer.any (·.names.contains word))
  return j

/-- Bracketed arguments can mix suppliers. A catalog has one owner. -/
private def ColumnSites.source? (sites : ColumnSites) (line : Nat) (word : String) :
    Option (Nat × Frame.Family × CellSource) := Id.run do
  let mut column := leadingName word
  let mut index := sites.rows.sites[line]?.getD 0
  for _ in [:index] do
    if index == 0 then break
    let group := sites.rows.groups[index]!
    let current := index
    index := group.parent
    if group.dependency.isEmpty then continue
    let some loop := group.loops.head? | continue
    let some j := columnIndex? column loop group.loops.tail | continue
    if let some arg := argument? sites.inputs group.dependency then
      let field? := (sites.cells[current]?.bind (·.get)).bind (·[j]?)
      return some (current,loop,field?.elim {home := arg.site} Thunk.get)
    column := group.dependency
  return none

/-- A list written inside a loop can reorder or repeat fields from the
    same supplied row. An open cell can also read an earlier column. -/
private def ColumnSites.projections (sites : ColumnSites) (line : Nat) (names : List String) :
    List Nat := Id.run do
  if sites.inputs.isEmpty || sites.assignment?.isNone && (sites.rows.at? line).all (fun g => g.loops.tail.isEmpty) then return []
  let mut i := sites.rows.sites[line]?.getD 0
  let mut groups := []
  let mut inline_ := sites.assignment?.isSome
  let mut supplied := false
  for _ in [:i] do
    if i == 0 then break
    let j := i
    let g := sites.rows.groups[j]!
    i := g.parent
    if g.dependency.isEmpty then continue
    let some loop := g.loops.head? | continue
    groups := j :: groups
    if g.dependency.front == '[' then
      inline_ := inline_ || names.any fun k =>
        (columnMatch? (leadingName k) (fun test => loop.names.findIdx? test)).isSome
    else if let some arg := argument? sites.inputs g.dependency then
      supplied := supplied || inline_ && arg.site != sites.home ||
        arg.text.front == '[' && arg.text.contains '{' && loop.rows.any (·.any Frame.Family.bracedName) ||
        (sites.cells[j]?.bind (·.get)).isSome && (inline_ || loop.rows.any (·.any composed))
  return if supplied then groups.reverse else []

/-- A cell already named in its supplier can share its spelling
    with a hole resolved by the helper. -/
private structure CellOrigin where
  home : Origin
  input? : Option String := none
  literal := false
  deriving BEq, Hashable

private abbrev Suppliers := List (String × CellOrigin)
private abbrev BoundRow := List (String × Option CellOrigin)

private def ColumnSites.project (sites : ColumnSites) (groups : List Nat)
    (names : List String) (receiving := false) : Array Suppliers := Id.run do
  let mut rows : Array BoundRow := #[names.map fun k => (k,none)]
  if let some a := sites.assignment? then
    rows := a.rows.map fun row =>
      let env := Frame.Substitution.environment a.names row
      names.map fun k => (substitute k env,none)
  for i in groups do
    let g := sites.rows.groups[i]!
    let some loop := g.loops.head? | continue
    if loop.rows.isEmpty then continue
    let arg? := argument? sites.inputs g.dependency
    -- Only a receiving member needs whole caller slots. Treating an
    -- embedded component as a cell can move its literal prefix to the helper.
    let cells := Core.deferredIndex fun _ =>
      (sites.cells[i]?.bind (·.get)) <|> if receiving then sites.publicRows? g else none
    let mut expanded := #[]
    let mut seen : Std.HashSet BoundRow := {}
    for current in rows do
      let fields := current.map fun (key,site?) =>
        if site?.isSome then none else
        columnIndex? (leadingName key) loop g.loops.tail
      let openCell := fun (entry : String × Option CellOrigin) => entry.2.isSome && composed entry.1
      if fields.all Option.isNone && !current.any openCell then
        expanded := expanded.push current
        continue
      for row in loop.rows, r in [:loop.rows.size] do
        let env := Frame.Substitution.environment loop.names row
        let values := current.zipWith (fun entry j? => match j? with
          | none =>
            if openCell entry then (symbolic (.pure sites.inputs) entry.1 env,entry.2) else entry
          | some j =>
            let site? := arg?.bind fun arg =>
              let list := arg.text.front == '['
              if list && Frame.Family.bracedName row[j]! then none else
              let field? := cells.get.bind (·[j]?)
              let home := field?.elim arg.site fun cell => cell.get.varying[r]?.getD cell.get.home
              let input? := field?.bind fun c => c.get.inputs[r]?.join
              some ({home,input?,literal := if list then !row[j]!.contains '{' else home != sites.home} : CellOrigin)
            (substitute entry.1 env,site?)) fields
        let (found,next) := seen.containsThenInsert values
        seen := next
        unless found do expanded := expanded.push values
    rows := expanded
  return rows.map (List.map fun (name,site?) =>
    (name,site?.getD {home := (argument? sites.inputs name).elim sites.home (·.site)}))

private def ColumnSites.select (sites : ColumnSites) (line : Nat) (word : String) : CellSites := Id.run do
  let mut cells : Std.HashMap String (List Origin) := {}
  let groups := sites.projections line [word]
  unless groups.isEmpty do
    -- Different inner lists may have supplied the catalog and its
    -- member. Follow both slots before joining their spelling.
    let parts := if word.front == '{' then (holeNames word).map marker else #[]
    let joint := parts.size > 1 && parts[0]? == some (leadingName word)
    let keys := if joint then parts.toList else [word]
    for row in sites.project groups keys do
      let some (name,owner) := row.head? | continue
      let site := owner.home
      let name := if joint then substitute word (.ofList (keys.zip (row.map Prod.fst))) else name
      let seen := cells.getD name []
      unless seen.contains site do cells := cells.insert name (site :: seen)
    return {cells}
  let some (_,loop,source) := sites.source? line word | return {}
  for row in loop.rows, site in source.varying do
    let name := symbolic (.pure sites.inputs) word (Frame.Substitution.environment loop.names row)
    let seen := cells.getD name []
    unless seen.contains site do cells := cells.insert name (site :: seen)
  return {defaults := [source.home],cells}

/-- A forwarded tuple can fix the receiving catalog while leaving one
    component of its member replaceable. Keep the receiver and its
    spelling choices in the same visit, even beside an open default. -/
private def ColumnSites.receivers (s : ColumnSites) (line : Nat) (term : String) :
    List (String × Origin) := Id.run do
  let some (_,book,member) := Frame.CodeColumns.operand? term | return []
  let fields := ((holeNames member).map marker).toList
  if fields.isEmpty then return []
  let names := book :: fields
  let groups := names.filterMap fun text => (s.source? line text).map Prod.fst
  if groups.isEmpty then return []
  let groups := groups.eraseDups.mergeSort (· ≥ ·)
  let mut out := []
  for row in s.project groups names (receiving := true) do
    let (catalog,origin) :: cells := row | continue
    if !cells.any (·.2.input?.isSome) then continue
    let bindings : Keys := .ofList (fields.zip (cells.map fun (value,cell) => cell.input?.getD value))
    let value := catalog ++ "::" ++ substitute member bindings
    out := (value,origin.home) :: out
  return out.reverse.eraseDups


private def ColumnSites.active (s : ColumnSites) (line : Nat) :=
  s.rows.sites[line]?.all fun i => s.margins.get[i]!.isSome

private def ColumnSites.assign (s : ColumnSites) (line : Nat) (holes : Array String)
    (exact : Array String := #[]) (inherited : Keys := {}) : ColumnSites :=
  let assignment? := (s.rows.at? line).bind fun g => (g.matching? holes true exact inherited).bind List.head?
  {s with assignment?}

private def ColumnSites.origins (sites : ColumnSites) (line : Nat) (text : String)
    (exact : Array String := #[]) :=
  (sites.assign line (holeNames text) exact).select line text

private def columnSources (home : Origin) (rows : Scopes) (inputs : Captured)
    (links : Thunk Links) (owners : Array OperandScope) : ColumnSites :=
  let rows := {rows with groups := rows.sourceRows?.getD rows.groups}
  let cells := rows.groups.map fun g => Core.deferredIndex fun _ => suppliedSites? g links owners home inputs
  {home,rows,inputs,cells,publicRows? := fun g => suppliedSites? g links owners home inputs true}

private abbrev Issuers := Std.HashMap String (Std.HashMap Origin Nat)

private structure ColumnBindings where
  words : Captured := {}
  slots : Std.HashMap (Nat × String × String) String := {}
  labels : Frame.Substitution.Bindings := {}
  issuers : Issuers := {}

private def ColumnBindings.restore (plan : ColumnBindings) (args : Captured) :=
  plan.words.fold (init := args) fun result k v =>
    if (argument? result k).isSome then result else result.insert k v

private def ColumnBindings.project (plan : ColumnBindings) (loops : List Frame.Family) :=
  if plan.slots.isEmpty then loops else loops.map fun l =>
    let rows := l.rows.mapIdx fun r row => row.mapIdx fun j cell =>
      plan.slots.getD (r,l.names[j]!,cell) cell
    {l with rows}

/-- A static argument can occur in several rows. Reuse its binding, but
    distinguish other suppliers of its name across the helper's loops. -/
private def ColumnSites.bindings (s : ColumnSites) (b : Review) (line : Nat) (issuers : Issuers) : ColumnBindings := Id.run do
  let mut result : ColumnBindings := {issuers}
  let mut assigned : Std.HashMap Fixed String := {}
  let mut i := s.rows.sites[line]?.getD 0
  for _ in [:i] do
    if i == 0 then break
    let g := s.rows.groups[i]!
    let cells? := s.cells[i]?
    i := g.parent
    let some loop := g.loops.head? | continue
    let some cells := cells?.bind (·.get) <|> s.publicRows? g | continue
    for column in loop.names, cell in cells, c in [:loop.names.size] do
      -- Syntax supplied by the client has no fixed lexical catalog.
      for (r,name) in cell.get.caller do
        result := {result with words := result.words.insertIfNew name none
                               slots := result.slots.insert (r,column,loop.rows[r]![c]!) name}
      for (r,a) in cell.get.words do
        let other? := argument? s.inputs a.text
        let sites := result.issuers.getD a.text {}
        -- The reader inherits public static names even when its only
        -- input is a list. Reserve that supplier before binding a row.
        let sites := if sites.isEmpty then
          (b.staticOrigin? a.text <|> other?.map (·.site)).elim sites (fun home => sites.insert home 0)
          else sites
        let j := sites.getD a.site sites.size
        let sites := if j == sites.size then sites.insert a.site j else sites
        result := {result with issuers := result.issuers.insert a.text sites}
        if !a.literal && j == 0 && other?.all (fun k => k.site == a.site && k.text == a.text) then
          result := {result with words := result.words.insert a.text (some a)}
        else
          let slot := assigned.getD a (marker (Frame.privateStem ++ "cell" ++ toString assigned.size))
          assigned := assigned.insert a slot
          let name := if j == 0 then a.text else marker s!"{Frame.Family.unbraced a.text}.{j}"
          let word := if a.literal then a else {a with text := slot}
          result := {result with words := result.words.insert slot (some word)
                                 slots := result.slots.insert (r,column,a.text) slot
                                 labels := (result.labels.insert slot name).insert
                                   (Frame.Family.unbraced slot) (Frame.Family.unbraced name)}
  return result

/-- A supplied collection can contain the same spelling from several
    files. Interpret its written cells in the scope that supplied them. -/
private def projectedOperands (b : Review) (owner : OperandScope) (tuples : Array OperandScope)
    (openDefault := false) : OperandScope × Links := Id.run do
  if owner.loops.isEmpty || (tuples.isEmpty && !(openDefault && b.hasCatalogs.get)) ||
      !(openDefault || b.hasTypes.get || b.hasCatalogs.get) then return (owner,{})
  let groups := owner.sites.get.rows
  let mut rows := owner.loops.toArray
  let mut inputs := owner.local_
  let mut early := owner.early
  let mut copied : Links := {}
  for g in loopScopes groups (groups.sites[owner.line]?.getD 0), loop in owner.loops, j in [:rows.size] do
    let home := owner.family.definitionId
    let table? := if openDefault && !g.literalList && g.rows?.isSome then
      some ((argument? owner.local_ g.dependency).elim home (·.site)) else none
    let cells? := if table?.isSome then some (owner,loop.rows,0) else do
      let (i,text) ← (input? owner.links.get g.dependency).bind Link.tuple?
      mixedCells? g tuples i text home owner.local_ true openDefault
    let some (o,cells,ordinal) := cells? | continue
    let mut spellings : Keys := {}
    if openDefault || o.family.definitionId != owner.family.definitionId then
      for row in cells, r in [:cells.size] do
        for cell in row, c in [:row.size] do
          if spellings.contains cell then continue
          if openDefault then
            -- A list default reads a preceding input before a loop can
            -- shadow it. Keep both the binding and its public spelling.
            let key := Frame.Family.roleKey cell
            let saved? : Option (Fixed × Link) := do
              -- A bare name in a table belongs to the file supplying
              -- the table. Save it if the receiver could select another.
              if let some site := table? then
                guard (Frame.Family.inputName cell && (site.1 != home.1 ||
                  (input? owner.local_ cell).isSome ||
                  g.loops.tail.any fun l => l.names.any (fun k => Frame.Family.roleKey k == key)))
                return ({site,text := cell,literal := true},{text := cell})
              return (← (argument? o.early cell).filter (!·.literal), ← input? o.route.get cell)
            let some (a,link) := saved? | continue
            let mut slot := key
            while (input? inputs (marker slot)).isSome ||
                owner.loops.any (fun l => l.names.any fun k => Frame.Family.roleKey k == slot) do
              slot := slot.push '_'
            let label := marker slot
            inputs := inputs.insert label (some a)
            early := early.insert label (some a)
            copied := copied.insert label link
            spellings := spellings.insert cell label
          else
            -- Give each forwarded cell a name in its supplying scope.
            let some a := (if composed cell then composedName o.family.definitionId o.early cell else none) <|>
              fixedName o.family.definitionId o.early cell | continue
            let label := s!"`{Frame.Family.roleKey g.dependency}.{r}.{c}`"
            inputs := inputs.insert label (some a)
            spellings := spellings.insert cell label
    if openDefault && spellings.isEmpty then continue
    rows := rows.modify j fun loop => {loop with
      rows := loop.rows.zipWith (fun row raw => row.extract 0 ordinal ++ raw.mapIdx fun c cell =>
        spellings.getD cell (if openDefault then row[ordinal+c]! else cell)) cells}
  if openDefault && copied.isEmpty then return (owner,{})
  let restore := fun (ls : Thunk Links) =>
    if copied.isEmpty then ls else ls.map fun values => values.insertMany copied.toList
  return ({owner with early,local_ := inputs,loops := rows.toList,links := restore owner.links,route := restore owner.route},copied)

-- A selector can use a supplied name before rebinding. An unmatched
-- quoted cell or explicit hole can keep its lexical spelling.
private def suppliedRows (names : Keys) (loop : Frame.Family) :=
  let rows := loop.rows.flatMap fun row =>
    if row.all (fun k => !names.contains k && k.front != '`' && Identifier.valid k) then #[row] else
    let prior := row.map (substitute · names)
    let lexical := row.map fun k =>
      let name := Frame.Family.roleKey k
      if names.contains k || !Identifier.valid name true then k else
      if Frame.Family.bracedName k then Frame.Family.unbraced k else name
    let choices := if row == prior then #[row] else #[row,prior]
    if choices.contains lexical then choices else choices.push lexical
  {loop with rows}

/-- Resolve code and layout reads from the same rows that supply a
    helper's operands, a static word or a branch condition. -/
private def expressionReads (f : Frame.DeclarationFamily) (b : Review) (known : Captured) (links : Thunk Links)
    (inputs : Thunk Keys) (loops : List Frame.Family) (procedural : Bool) (source : String)
    (static_ := false) (operands? : Option Cursor := none) : CatalogReads :=
  let caller := operands?.isSome
  let values := layoutLinks links.get
  let values := if !caller || !values.values.any (fun a => a.expression?.any (!·.isEmpty)) then values else
    values.map fun _ a => {a with layouts := a.expression?.getD [] ++ a.layouts}
  let qualified := source.contains ':' || source.contains '.'
  let indexed := operands?.any fun c => Id.run do
    if source.contains '[' || source.contains '.' then return true
    let names := b.names f.file
    let catalog := fun (word : String) (member : Bool) =>
      -- Whole inputs already contribute their known values and row cells.
      -- A literal prefix can also construct a catalog name.
      let n := if Frame.Family.bracedName word then Frame.Family.roleKey word else Source.labelName word
      n.contains '{' || names.tables.contains n || names.codes.contains n &&
        (!member || ((b.books f.file).group? n).any fun g => !(g.columns.get.val.toOption.getD #[]).isEmpty)
    for i in [c.pos:c.tokens.size] do
      if c.tokens[i-1]?.any (·.text == "::") then continue
      if catalog c.tokens[i]!.text (c.tokens[i+1]?.any (·.text == "::")) then return true
    let role := Frame.Family.roleKey
    let offered := fun (member : Bool) =>
      let cell := fun (text : String) =>
        let word := if member then (Source.memberParts? text).elim text Prod.fst else text
        !word.front.isDigit && (word.contains '.' || word.contains ':' || word.contains '[' ||
          word.front == '(' || member && !Identifier.valid (role word) true || catalog word member)
      known.values.any (·.any fun a =>
        a.site.1 != f.file || a.column?.isSome || member && a.spelling?.isSome || cell a.text) ||
        loops.any fun l => l.rows.any fun row => row.any cell
    unless offered false do return false
    if qualified || source.contains '{' || source.contains '`' then return true
    -- A bare capture or private static word keeps its name. A matching
    -- syntax slot or column can still offer a catalog. A row of scalar
    -- members needs review only if a field can come from its scope.
    let fields := Thunk.mk fun _ => offered true
    for i in [c.pos:c.tokens.size] do
      let word := c.tokens[i]!.text
      unless Identifier.valid word true do continue
      if !(known.contains word || f.locals.keys.contains word) ||
          (argument? known word).isSome || inputs.get.keys.any (fun k => role k == word) then return true
      for l in loops do
        for j in [:l.names.size] do
          if role l.names[j]! != word then continue
          if l.names[j]! != word then return true
          for row in l.rows do
            let some text := row[j]? | continue
            if !text.front.isDigit && (fields.get || !(Source.memberParts? text).any (fun (_,key) =>
                Identifier.valid (role key) true)) then return true
    return false
  if !indexed && !qualified && values.isEmpty && !((caller || source.contains '(') && b.hasTypes.get) then {} else
  let read := fun (scope : Thunk Captured) (terms : Array String) =>
    let (lexical,live) := lexicalInputs f loops scope
    let direct := if qualified then terms.toList.flatMap (operandReads b f.definitionId lexical) else []
    let layouts := terms.toList.flatMap fun word => layoutTypes b f loops scope word values static_ caller
    let offered := if !indexed then [] else terms.toList.map fun word =>
      -- A caller-selected fragment can use the same name as a
      -- scalar and as an offset row, even if it supplies the index.
      let ts := rejoinedTokens word (codeTokens f.definitionId word)
      let view := {b with place := fun root catalog => live root || b.place root catalog}
      let select := openSelections view f.definitionId (literals lexical.get) lexical ts
      let (cells,rows) := select (.offer true)
      (cells,(select (.offer false)).2 ++ rows)
    ({direct := direct ++ offered.flatMap Prod.fst,layouts,columnTypes := offered.flatMap Prod.snd} : CatalogReads)
  let scope := Thunk.pure known
  if loops.isEmpty then read scope #[source] else if !procedural then
    let (scope,terms) := loopRows (symbolic scope) scope loops source
    read scope terms
  else
    let role := Frame.Family.roleKey
    let forwarded := static_ && !b.supplied.isEmpty
    let supplied := if !forwarded then {} else known.filterMap fun _ a =>
      (a.filter fun v => v.literal || Identifier.valid (role v.text) true).map (·.text)
    let loops := if supplied.isEmpty then loops else loops.map (suppliedRows supplied)
    let words := Thunk.mk fun _ => operandGroups source true
    let slots := Thunk.mk fun _ => statementRows f known loops
    let selected := Thunk.mk fun _ =>
      let (paths,_,earlier) := matchingColumns f known links inputs loops words
        (fun words => words.map fun ks => ks.toList.map role) none (aliases := supplied)
      let slots? := if !source.contains '{' && paths.all List.isEmpty && exactColumns loops &&
          !f.parameters.any (fun p => p.key.front == '{') then none else slots.get
      -- A protected input can also name a lexical type or catalog.
      let held := if supplied.isEmpty then [] else
        supplied.values.filter fun k => k.front == '`' && words.get.any (fun g => g[0]? == some k)
      let select := fun pairs =>
        let slots? := pairedSlots loops slots? pairs earlier
        let read := fun slots? => selectedRows known loops slots? none [source] String.join b.supplied
        let primary := read slots?
        if held.isEmpty then primary else
          let more := slots?.map fun (names,idx,ks) =>
            (held.foldl (fun e k => e.insert k (role k)) names,idx,ks)
          (primary.1,primary.2 ++ (read more).2)
      if paths.size > 1 && loops.all (fun l => l.argument?.isNone && !l.rows.isEmpty) then
        (paths.toList.map (Prod.snd ∘ select)).eraseDups.map (read scope)
      else paths.toList.map fun pairs =>
        let (env,terms) := select pairs
        read (.pure env) terms
    -- A supplied spelling can survive a row that binds the same name.
    -- Match the assembled name while its row components are still open.
    let rows : List CatalogReads := Id.run do
      unless static_ && qualified && !inputs.get.isEmpty do return selected.get
      let code := source.contains ':'
      unless code || b.hasTypes.get do return selected.get
      let varied := (inputs.get.keys.filter (fun k => (links.get[k]?).any (·.argument))).map role
      if varied.isEmpty then return selected.get
      let bound := (loops.flatMap fun l => (Frame.Family.boundNames true l.names.toList).map role).eraseDups
      let cells := loops.flatMap fun l => l.rows.toList.flatMap fun row =>
        (l.names.toList.zip row.toList).filter (·.1 != "_")
      let earlier := (cells.map fun (_,v) => role v).filter varied.contains
      let compound := source.contains '{' && words.get.any (·.any composed)
      let shared := varied.filter bound.contains
      unless !earlier.isEmpty || !shared.isEmpty && (forwarded || !bound.tail.isEmpty && compound ||
          (code || !bound.tail.isEmpty) && slots.get.isSome) do return selected.get
      let heads := words.get.filterMap (·[0]?)
      let operands := heads.map leadingName
      let protected_ := if !forwarded then [] else operands.filter fun k =>
        k.contains '`' || inputs.get.keys.any (fun name => name.contains '`' && role k == role name)
      let names := bound ++ earlier ++ protected_.map role
      let free := known.filter fun k _ => !names.contains (role k)
      let roots := operands.filter fun k => names.contains (role k)
      let whole := heads.any roots.contains
      let term := substitute source (.ofList (roots.map fun k => (k,marker k)))
      -- If a fresh column copies a single input, the open parts of
      -- the same assembled name repeat its spelling.
      let term := if forwarded || !shared.isEmpty || !compound then term else
        match loops,cells with
        | [l],[(k,v)] =>
          if l.argument?.isSome || !inputs.get.contains v || !varied.contains v then term else
          let key := marker k
          let value := marker v
          -- Keep the leading hole, which names the lookup scope.
          if roots.contains key then term.replace value key else term.replace key value
        | _,_ => term
      let pick := fun (raw : Option Fixed) =>
        let args := roots.foldl (init := free) fun env k =>
          env.insert k (some (raw.getD {site := f.definitionId,text := marker k}))
        read (.pure args) #[term]
      -- A literal prefix fixes the catalog or type's scope. Open
      -- components already cover each selection of the row.
      if !forwarded && roots.isEmpty && term == source && heads.any composed &&
          heads.all (fun k => k.front != '{' && !known.contains k) then
        return [pick none]
      let rows := selected.get
      let rows := if !whole || heads.any composed then pick none :: rows else rows
      unless whole do return rows
      -- A whole operand can select another column or retain the input's name.
      let literal := fun (k : String) =>
        ({site := f.definitionId,text := if Frame.Family.bracedName k then role k else k} : Fixed)
      let columns := roots.map role ++ shared
      let terms := cells.filterMap fun (k,v) =>
        if code || forwarded || !earlier.isEmpty || columns.any (· != role k) then some v else none
      let named := if code then roots ++ terms else terms
      let args := (named.map literal ++ terms.filterMap (argument? known)).eraseDups
      return args.map (pick ∘ some) ++ rows
    {direct := rows.flatMap (·.direct),columnTypes := rows.flatMap (·.columnTypes),
     layouts := (rows.map (·.layouts)).eraseDups.flatten}

/-- A parameter such as `book` can select a catalog even in `book::One`. -/
private def indexedInputs (b : Review) (f : Frame.DeclarationFamily) (scope : Thunk Captured) :=
  Core.deferredIndex fun _ =>
    !(b.tables f.file).workers.isEmpty || f.parameters.any fun p =>
      !p.input.captured && (scope.get[p.key]?.join).any (fun a => a.column?.isSome || a.text.contains ':' || a.site.1 != f.file && a.indexed)

/-- A supplied code can occur only in the expanded suffix. -/
private def selectorPrice (links : Thunk Links) : String → Bool :=
  let priced := links.map fun inputs => inputs.values.any (!·.reads.isEmpty)
  fun text => selectsCode text true || text.contains '{' && (text.contains '(' || text.contains '.') && priced.get

private def hasSelector (f : Frame.DeclarationFamily) (price : String → Bool) (indexed : Thunk Bool) (args : Thunk Captured) (text : String) : Bool :=
  price text || scan 0 ||
    spacedMember text true && indexed.get && args.get.values.any (·.any Fixed.memberInput)
where
  scan (i : Nat) : Bool :=
    let j := Vive.Text.scan text (fun c => c != '[' && c != '{') i
    if j < text.utf8ByteSize then
      indexed.get && (text.get ⟨j⟩ == '[' ||
        let stop := Frame.Substitution.holeEnd text ⟨j⟩
        text.get stop == '}' && (argument? args.get (text.extract ⟨j⟩ (text.next stop))).any Fixed.indexed ||
          scan (j+1))
    else
      let row := text.toSubstring.trimLeft
      (Frame.FamilyDirective.starts row "for" || f.locals.selected?.any (fun h =>
        h.commands.any (Frame.FamilyDirective.starts row))) &&
        args.get.values.any (·.any Fixed.indexed)
  termination_by text.utf8ByteSize-i
  decreasing_by
    have : i ≤ j := Vive.Text.skip_ge text text.endPos _ ⟨i⟩
    omega

private def emptyRows (g : TemplateDeclarations.Scope) :=
  g.literalList && (g.dependency == "[]" || g.rows?.any (·.isEmpty)) &&
    g.loops.head?.any (fun l => l.argument?.isNone && l.rows.isEmpty)

/-- A closed arm contributes no reads. A known selected arm expands
    into its parent's block, where its places stay visible. -/
private def workerMargins (f : Frame.DeclarationFamily) (scopes : Scopes)
    (inputs : Thunk Links := .pure {}) (entry := false) : Array (Option Nat) := Id.run do
  let includeName := fun (keys : Keys) n (bare : Bool) =>
    let name := Frame.Family.roleKey n
    let quoted := "`" ++ name ++ "`"
    let keys := (keys.insert (marker name) name).insert (marker quoted) name
    if bare then (keys.insert name name).insert quoted name else keys
  let openNames := Core.deferredIndex fun _ =>
    f.parameters.foldl (init := ({} : Keys)) fun keys p =>
      match inputs.get[p.key]? with
      | some link =>
        if p.input.captured || !link.argument then keys else
        -- A buyer can forward a protected column through a hole
        -- before entry, just as an intermediate helper can.
        let keys := includeName keys p.key false
        if entry || link.interpolation == .supplied then keys.insert p.key p.key else keys
      | none => keys
  let varies := fun (loops : List Frame.Family) (text : String) => Id.run do
    let mut keys := openNames.get
    if keys.isEmpty then return false
    for l in loops.reverse do
      if l.rows.size == 1 then
        let earlier := keys
        for n in l.names, word in l.rows[0]! do
          if !(mentions earlier {} word).isEmpty then keys := includeName keys n true
    return !(mentions keys {} text).isEmpty
  let mut margins := #[]
  let mut previous : Std.HashMap Nat (Option Bool) := {}
  for g in scopes.groups do
    -- A protected caller column can supply the guard's input even
    -- when a private singleton with the same name compares false.
    let value := g.test?.get
    let value := if value.isSome && varies g.loops g.selector then scopes.invariant? f g true else value
    let test := if g.selector == "static else" then (previous[g.parent]?).join.map not else value
    previous := previous.insert g.parent value
    let empty := emptyRows g || g.bounds?.get.any (fun b => b.1 >= b.2) && !varies g.loops.tail g.dependency
    let margin := if test == some false || empty then none else
      let shift := if test == some true then g.indent - Frame.FamilyBody.padding f.body[g.site]! else 0
      (margins[g.parent]?.getD (some 0)).map (· + shift)
    margins := margins.push margin
  return margins

private structure LivePlaces where
  introduced : Nat := 0
  names : Std.HashSet String := {}
  deriving Inhabited

/-- Follow the worker's ordinary places in source order. Traversal
    binders live only in the indented body. -/
private def workerPlaces (f : Frame.DeclarationFamily) (scopes : Scopes) (margins : Array (Option Nat)) :
    Array LivePlaces := Id.run do
  let mut places := Array.replicate f.body.size ({} : LivePlaces)
  let mut stack : List (Nat × LivePlaces) := []
  let mut plain : Std.HashSet String := {}
  for text in f.body, i in [:f.body.size] do
    let some shift := (scopes.sites[i]?.map (margins[·]!)).getD (some 0) | continue
    unless Frame.FamilyBody.content text do continue
    let heading := (scopes.at? i).all (·.body?.isNone)
    if heading && !Source.Bodies.logicalHead text.toSubstring.trimLeft then continue
    let ts := if !heading && plain.contains text then #[] else Frame.rowTemplate (codeTokens f.definitionId text)
    if heading then
      let inputs := (Frame.Logical.workerNames ts (Frame.Logical.nameIndex ts + 1)).1
      stack := [(0,⟨i+1,Std.HashSet.ofList (inputs.map (Source.memberName ∘ Token.text))⟩)]
    let indent := Frame.FamilyBody.padding text - shift
    stack := stack.dropWhile (·.1 > indent)
    let visible := (stack.head?.map Prod.snd).getD {}
    places := places.set! i visible
    if heading || ts.isEmpty then continue
    let added := Frame.FragmentLocals.targets {} ts
    if added.isEmpty then
      plain := plain.insert text
      continue
    let loop := ts[0]!.text == "for" || Frame.Logical.Calls.loopHead ts[0]! ts[1]?
    let level := if loop then indent + 1 else indent
    stack := (level,⟨i+1,visible.names.insertMany added⟩) :: stack.dropWhile (·.1 == level)
  return places

/-- A private place shadowing a protected input supplies its literal
spelling to a layout or catalog selector. An actual static column or
word supplies its value instead. Only an interpolated name is affected. -/
private def placeShadows? (f : Frame.DeclarationFamily) : Option (Nat → Captured → Captured) := do
  guard (!f.locals.spans.isEmpty && f.parameters.any (·.key.front == '`'))
  let bindings := f.locals.spans.filterMap fun (name,spans) => do
    guard (f.parameters.any (·.key == "`" ++ name ++ "`"))
    let spans := spans.filter fun span =>
      let row := f.body[span.1]!
      if !Frame.FamilyDirective.starts row.toSubstring.trimLeft "static" then true else
        let ts := Frame.rowTemplate (codeTokens f.definitionId row)
        -- A generated suffix leaves the literal prefix as a private role.
        Frame.FamilyDirective.operation ts 0 == "let" && ts[1]!.text != name
    guard (!spans.isEmpty)
    return (marker name,name,spans)
  guard (!bindings.isEmpty)
  return fun i args => bindings.foldl (init := args) fun values (hole,name,spans) =>
    if spans.any (fun (first,stop) => first < i && i < stop) then
      values.insertIfNew hole (some {site := f.definitionId,text := name})
    else values

private def registerWord (m : Keys) (k : String) :=
  if m.contains k then m else (m.insert k k).insert ("`" ++ k ++ "`") k

private def privateWords (f : Frame.DeclarationFamily) :=
  let ranges := Std.HashSet.ofList (f.locals.spans.toList.map Prod.fst)
  let slots := Std.HashSet.ofList (f.locals.keys.toList.filter fun k => !ranges.contains k)
  let names := (f.locals.keys ++ f.names).foldl (fun m k => registerWord m (Frame.Family.roleKey k)) {}
  (slots,names)

private def staticInput (path : CallPath) (slot : String) :=
  path.root.parameters.any fun p => p.key == slot && (p.input matches .capture .constant)

private abbrev OrdinalLabels := Array (String × Nat)

-- An earlier word can execute even if a later call under it is skipped.
-- Only tests already enclosing the word restrict its catalog.
private def visibleLabels (b : Review) (keys : Thunk Keys) (selectors : Thunk Scopes)
    (site : Nat) (key : String) (labels : OrdinalLabels) : OrdinalLabels := Id.run do
  let some path := b.callPath? | return labels
  let some slot := input? keys.get key | return labels
  unless staticInput path slot do return labels
  let (_,_,tests) := (Scopes.projection? selectors site [] true true true false (some path)).getD ([],[],[])
  let local_ := tests.filterMap fun (k,v) => if input? keys.get k == some slot then v else none
  let outer := path.tests.filterMap fun (k,v) => if k == slot then v else none
  if local_.isEmpty && outer.isEmpty then return labels
  let bounds := (local_ ++ outer).filterMap (·.get)
  return labels.filter fun (_,n) => bounds.all fun (i,same) => (i == n) == same

/-- A statement's selected operand sees live private words. Dispatch
    itself still reads the declaration's earlier scope. -/
private def operandWords (f : Frame.DeclarationFamily) (b : Review) (depth : Nat → Nat)
    (private_ : Std.HashSet String × Keys) (visible : Nat → String → OrdinalLabels → OrdinalLabels) :
    List (Nat × String) → Option String → Captured → List Frame.Family → Captured × List Frame.Family × Observed × List String × Std.HashMap String NameInput :=
  let scope : Frame.StaticWord.Scope := {codes := .pure (.ok (b.books f.file))}
  let literal := fun (text : String) => some ({site := f.definitionId,text,literal := true} : Fixed)
  fun words source? known loops => Id.run do
    -- Follow dependencies back to their declarations, then read them in order.
    let (slots,names) := private_
    let names := words.foldl (fun m (_,k) => registerWord m (Frame.Family.roleKey k)) names
    let mut needed := source?.elim {} (mentions names {})
    let mut active := []
    let columns := if source?.isNone then #[] else loops.toArray
    let mut first := 0
    for (i,key) in words do
      -- A forwarded column can read an earlier word even when its
      -- name never appears in the call. Follow only the used cells.
      unless columns.isEmpty do
        let stop := columns.size - depth i
        for column in columns[first:stop] do
          let prior := needed
          for name in column.names, k in [:column.names.size] do
            if prior.contains (Frame.Family.roleKey name) then
              for row in column.rows do needed := mentions names needed row[k]!
        first := stop
      if source?.isSome && !needed.contains (Frame.Family.roleKey key) then continue
      active := i :: active
      needed := mentions names needed f.body[i]!
    let mut env := known
    let keys := if source?.isNone then slots.toList else needed.toList.flatMap fun k => [k,"`" ++ k ++ "`"]
    for k in keys do
      if slots.contains k && (input? known (marker k)).isNone then
        env := env.insert (marker k) (literal (Source.memberName k))
    let mut selected := loops
    let mut tags := []
    let mut openNames := []
    let mut ordinals : Std.HashMap String NameInput := {}
    for i in active do
      let (_, .ok raw) := f.selector i | continue
      let head := Frame.rowTemplate raw
      let .ok (key,c) := Frame.StaticWord.binder f.file head 0 | continue
      -- A later binding replaces the whole selection, including the
      -- input it relates to. A literal may have no ordinal input.
      ordinals := ordinals.erase key
      let site := head[0]!.toSite
      let ts := head.extract c.pos (Frame.StaticWord.lineEnd head site.line c.pos)
      -- A name from a word binds like a row at its declaration depth.
      let rank := loops.length - depth i
      let outer := selected.drop rank
      let bind := symbolicColumns (.pure env) outer
      let replace := fun (xs : Array String) (keys : Keys) => xs.map fun name =>
        if !Frame.Family.bracedName name || keys.contains name || (input? env name).isNone then
          if name.contains '{' && !Identifier.privateName name then bind name keys else Frame.bindName keys name
        else
        if env.contains name then name else
        let plain := Frame.Family.unbraced name
        -- A generated heading binds the hole to the formal's spelling.
        -- In a fragment the bare column can supply that hole directly.
        let key := if env.contains plain then plain else "`" ++ plain ++ "`"
        if f.statements || key.front != '`' then keys.getD plain name else
          (keys[key]? <|> keys[marker key]? <|> keys[marker (Source.memberName key)]?).getD name
      let (args,rows) := loopRows replace (.pure env) outer (ts.map (·.text))
      let fixed := literals args.get
      let mut choices := #[]
      for row in rows do
        let terms := ts.mapIdx fun k t => Frame.RowBinding.token fixed {t with text := row[k]!}
        -- In nameof(catalog,ordinal), look up the input before parsing its
        -- spelling as a catalog name. Quoted and protected slots can differ.
        let open_ := row[2]?.filter fun k => (input? args.get k).any (fun a => !a.any (·.literal))
        if open_.isSome || row[0]?.any args.get.contains || row.any (fun part => part.contains '{' || part.contains '`') then
          -- Preserve separators and joined pieces while using the
          -- same catalog selection as an argument or default.
          let source := row.mapIdx fun k part =>
            if k == 0 || Frame.Template.adjacent ts (k-1) then part else " " ++ part
          let term := String.join source.toList
          if nameApplication args.get.contains term &&
              row[2]?.any (fun k => b.openCatalog (marker (leadingName k))) then
            openNames := Frame.Family.unbraced key :: openNames
          let (prices,names) := nameOperands f b args term
          tags := prices ++ tags
          unless names.isEmpty do
            choices := choices ++ names.toArray.map (fun name => #[name])
            continue
        let query := open_.elim terms fun k => terms.modify 2 fun t => t.toSite.token (Frame.Family.roleKey k)
        if let some (catalog,ordinal) := Frame.StaticWord.nameOf? query then
          if open_.any (fun k => Frame.Family.roleKey k == catalog.text) then
            openNames := Frame.Family.unbraced key :: openNames
          let source := row[2]!
          let catalog := if Frame.Family.roleKey source == catalog.text then {catalog with text := source} else catalog
          let some (name,members,all) := memberChoices f b args.get catalog ordinal site | continue
          let mut charged := members
          if all && rows.size == 1 && ordinal.size == 1 && Frame.Family.bracedName key then
            let slot := ordinal[0]!.text
            unless words.any (fun (j,k) => j < i && k == slot) do
              ordinals := ordinals.insert key (slot,members)
              charged := visible i slot members
          choices := choices ++ members.map fun (n,_) => #[n]
          if all || rows.size > 1 then
            tags := charged.toList.map (fun (k,n) => (#[site.token (name ++ "::" ++ k)],Int.ofNat n)) ++ tags
        else if !f.parameters.any (fun p => Frame.Family.roleKey p.key == Frame.Family.roleKey key) then
          if let .ok value := Frame.StaticWord.initializer scope f.file terms site then
            if rows.size == 1 then env := env.insert key (literal value)
            else choices := choices.push #[value]
      -- A forwarded label still depends on the catalog the caller supplies.
      if openNames.contains (Frame.Family.unbraced key) then
        let open_ : Fixed := {site := f.definitionId,text := marker key,literal := true,openWord := true}
        env := env.insert key (some open_)
        continue
      unless choices.isEmpty do
        selected := selected.take rank ++ ({names := #[key],rows := choices} : Frame.Family) :: outer
    return (env,selected,tags,openNames,ordinals)

/-- Bind a local's layout before a later default selects a field of it. -/
private def layoutLocals (f : Frame.DeclarationFamily) (b : Review) (args : Thunk Captured)
    (row : String) (site : Nat) : LayoutScope := Id.run do
  let starts := Frame.FamilyDirective.starts row.toSubstring.trimLeft
  unless starts "let" || starts "place" || (row.contains ':' && row.contains '=') do return b.layout
  let tokens := (Frame.rowTemplate (codeTokens f.definitionId row)).map (layoutField b f.definitionId args)
  let groups := (b.layout.worker?.map (·.shape.inputGroups)).getD {}
  let tokens := (Frame.Logical.InputGroup.bind f.file groups tokens).toOption.getD tokens
  let calls := b.headers.get.calls
  let infer := fun e => (layoutViews f b e).map Core.Ty.spelling
  let bind := fun (s : LayoutScope) (key : Token) (tys : List String) =>
    if tys.isEmpty then s else {s with site? := some site,names := s.names.insert key.text tys}
  let mut ctx := b.layout
  let mut cursor : Cursor := {path := f.file,tokens}
  if starts "place" then
    let .ok (p,_) := Pass.finish (Frame.Logical.placeBinding Frame.valueExpression) {cursor with pos := 1}
      | return ctx
    -- Only the element type is needed. These coordinates are never read.
    let indices := p.items.map fun _ => PlaceIndex.literal 0
    let mut names : Std.TreeMap String (List String) := {}
    for ty in infer (.name p.target) do
      let types := ({} : Std.HashMap String String).insert p.target.text ty
      let .ok fields := p.resolve calls b.shapes types {} p.path indices | continue
      for (key,v) in fields do
        names := names.insert key.text (v.ty :: names.getD key.text [])
    for (key,tys) in names do
      ctx := {ctx with site? := some site,names := ctx.names.insert key tys.reverse.eraseDups}
    return ctx
  let compact := !starts "let"
  if compact && (Frame.Logical.viewInitializer? tokens 0).isNone then
    if let .ok ((keys,true),c) := Pass.finish Frame.tupleHead cursor then
      cursor := c
      for key in keys do
        let .ok (e,next) := Pass.finish Frame.resultOperand cursor | break
        if keys.size > 1 then
          if let some outputs := layoutResults? calls f.file e then
            if outputs.length == keys.size then
              return (keys.toList.zip outputs).foldl (fun s (k,ty) => bind s k ty.toList) ctx
        ctx := bind ctx key (infer e)
        cursor := {next with pos := next.pos + if tokens[next.pos]?.any (·.text == ",") then 1 else 0}
      return ctx
  if !compact then cursor := {cursor with pos := 1}
  for _ in [:tokens.size] do
    let .ok (group,c) := Pass.finish (Frame.localGroup compact) cursor | break
    let ty := if let some ty := group.ty? then [ty] else group.initial?.elim [] infer
    for key in group.first :: group.rest do ctx := bind ctx key ty
    if compact then break
    let .ok (true,next) := Pass.finish Frame.DeclarationFamily.moreLocals c | break
    cursor := next
  return ctx

/-- A list inside a loop can forward a column under a new name. -/
private def issuedColumn (supplied : TemplateDeclarations.Scope → String → Bool) : List TemplateDeclarations.Scope → String → Bool
  | [], _ => false
  | g :: outer, name =>
    let slot? := g.loops.head?.bind fun loop =>
      (loop.names.findIdx? fun k => k == name || k == marker name).map (loop,·)
    if let some (loop,j) := slot? then
      supplied g loop.names[j]! || g.literalList && loop.rows.any fun row =>
        let cell := row[j]!
        if cell.contains '{' then (holeNames cell).any (issuedColumn supplied outer)
        else issuedColumn supplied outer cell
    else issuedColumn supplied outer name

/-- Marked reads in one statement scope share the same column names. -/
private def priceHoles (f : Frame.DeclarationFamily) (scopes : Scopes) :
    Std.HashMap Nat (Array String) := Id.run do
  let mut required : Std.HashMap Nat (List String) := {}
  for text in f.body, k in scopes.sites do
    if !text.contains '{' || !Vive.Text.hasPair text ':' then continue
    let row := text.toSubstring.trimLeft
    if Frame.FamilyDirective.starts row "expand" || Frame.FamilyDirective.starts row "static" then continue
    required := required.insert k ((holeNames text).toList ++ required.getD k [])
  return required.map fun _ names => (Std.HashSet.ofList names).toArray

/-- The written catalog stays lexical when the caller supplies a
    different name. A matching field can also select this operand. -/
private def bareColumn? (scope : TemplateDeclarations.Scope) (required : Thunk (Array String))
    (text : String) : Option String := do
  let matches_ ← scope.selected?
  let key := leadingName text
  guard (key.front != '{' && Frame.Family.inputName key)
  let matchesKey := (matches_ #[] #[key]).filter (·.1 == key)
  guard (!matchesKey.isEmpty)
  -- Mandatory names can exhaust the slots in a supplied tuple.
  if !required.get.isEmpty then
    let unbound := required.get.filter fun name => !scope.loops.any (·.names.contains (marker name))
    let choices := matches_ unbound #[] ++ matchesKey
    let names := Std.HashSet.ofArray (choices.map fun (name,_) => Frame.Family.roleKey name)
    let fields := Std.HashSet.ofArray (choices.map fun (_,c) => (c.header,c.key))
    guard (names.size <= fields.size)
  return key

/-- Match a quoted component against the live operands of this
    statement. Issuance still consumes the original physical rows. -/
private def reviewPieces (f : Frame.DeclarationFamily) (scopes : Scopes) (line : Nat) (text : String) :=
  if !text.contains '`' then text else
  let group? := scopes.at? line
  let column := fun k => group?.any fun g => g.loops.any (·.names.contains k) ||
    g.bindings.contains k && !f.names.contains k
  issuedPieces text (fun k => f.names.contains k || column k)
    (fun k => column k || f.parameters.any (fun p => p.key == k && p.input matches .capture .constant))

/-- Workers have separate local places. A static selection inherits the
    places visible on entering its enclosing scope. -/
private def layoutScopes (f : Frame.DeclarationFamily) (b : Review) (args : Thunk Captured)
    (outer? : Option Projection) (headers : Array Heading) : Array LayoutScope := Id.run do
  let scopes := (scopedSelectors f b args.get (placeholders f) outer? (workerBodies := true)).get
  let sites := Std.HashMap.ofList (headers.toList.map fun h => (h.site,h))
  let root := fun j => (sites[j]?).elim ({} : LayoutScope) fun w => {site? := some w.site,worker? := some w}
  if scopes.sites.isEmpty then return f.body.mapIdx fun j _ => root j
  let mut active : Std.HashMap Nat (List (Nat × LayoutScope)) := {}
  let mut inputs := Array.mkEmpty f.body.size
  for row in f.body, j in [:f.body.size] do
    let k := scopes.sites[j]!
    let g := scopes.groups[k]!
    let initial := if f.statements then {} else root (g.body?.getD j)
    let inherited := if scopes.groups[g.parent]!.body? == g.body? then active[g.parent]? else none
    let text := row.toSubstring.trimLeft
    let margin := text.startPos.byteIdx
    let stack := ((active[k]? <|> inherited).getD []).dropWhile (·.1 > margin)
    let ctx := (stack.head?.map Prod.snd).getD initial
    inputs := inputs.push ctx
    if g.body?.isSome && !text.isEmpty then
      let next := layoutLocals f {b with layout := ctx} args row j
      active := active.insert k ((margin,next) :: stack.dropWhile (·.1 == margin))
  return inputs

/-- A static binding derived from an open slot can remain unbound
    after expansion. A copy of a static input retains that slot. -/
private def openStatementWords (node : Invocation) (rows : Array Frame.ExpandedRow) (headers : Nat) :=
  if node.openValues.isEmpty then node else Id.run do
    let mut keys := node.openValues
    for i in [:headers] do
      let row := rows[i]!.text
      unless Frame.FamilyDirective.control? row.toSubstring.trimLeft == some "let" do continue
      let .ok raw := lex "" row 1 | continue
      let .ok (key,c) := Frame.StaticWord.binder "" (Frame.rowTemplate raw) 0 | continue
      let copy := if c.pos+2 == c.tokens.size then keys.getD c.tokens[c.pos]!.text key else key
      keys := keys.insert key (if copy.startsWith Frame.privateStem then copy else key)
      if c.tokens[c.pos]?.any (·.operandName.text == "nameof") then
        let slot := Frame.Logical.Static.labelSlot (i+1)
        keys := keys.insert slot slot
    return {node with openValues := keys}

private abbrev GuardTest := String × Sum String Int

/-- The binder has substituted this iteration's private columns. Only a
    static input is a single value. Raw syntax can change the whole test. -/
private def predicate? (file : String) (rows : Array Frame.ExpandedRow) (row : Array Token) :
    Option (Bool × GuardTest) := do
  let head ← row[0]?
  guard (row[1]?.any (·.text == "if"))
  let source := rows[head.line-1]!
  let second := rows[head.line+1]?.any fun g =>
    Frame.FamilyDirective.control? g.text.toSubstring.trimLeft == some "else" &&
      Frame.FamilyBody.padding source.text == Frame.FamilyBody.padding g.text
  let terms := (row.extract 2 row.size).toList.map fun t =>
    let slot := Frame.Family.unbraced t.text
    if slot.startsWith Frame.privateStem then slot else t.text
  let ts ← (lex file (" ".intercalate terms) 1).toOption
  let (.binary op x y,_) ← (Pass.finish (Vive.Surface.expression <* expect "<eof>")
    {path := file,tokens := ts,pos := 0}).toOption | none
  guard (op.text == "!=" || op.text == "==")
  let same := (op.text == "==") != second
  let slot? : Expr → Option String
    | .name t => if t.text.startsWith Frame.privateStem then some t.text else none
    | _ => none
  -- An untyped expression such as ~0 takes its width from the other operand.
  let atom : Expr → Option Int
    | .boolean _ v => some (if v then 1 else 0)
    | e => Frame.integerAtom? e
  match slot? x,slot? y with
  | some a,some b => return (same,a,.inl b)
  | some a,none => return (same,a,.inr (← atom y))
  | none,some b => return (same,b,.inr (← atom x))
  | _,_ => none

/-- Two compared static inputs can share a value but spell it differently. -/
private def equalityInputs? (facts : List GuardTest) : Option (List (String × Int)) := do
  let mut pins : Std.HashMap String Int := {}
  let mut aliases := []
  for (key,value) in facts do
    match value with
    | .inl other => aliases := (key,other) :: aliases
    | .inr n =>
      guard (pins.getD key n == n)
      pins := pins.insert key n
  for _ in [:aliases.length] do
    let before := pins.size
    for (x,y) in aliases do
      if let some n := pins[x]? then
        guard (pins.getD y n == n)
        pins := pins.insertIfNew y n
      else if let some n := pins[y]? then pins := pins.insert x n
    if before == pins.size then break
  return pins.toList

/-- Match the declarations in the selected scope. Several inputs may
    each spell one as 1 or true without producing every combination. -/
private def guardedTerms (b : Review) (pins : List (String × Int)) (a : Fixed) := Id.run do
  if pins.isEmpty then return [a]
  let [(file,key)] := a.refs | return [a]
  let rule : String → Option SlotRule := fun k => do
    let n ← pins.lookup (Frame.Family.unbraced k)
    return fun _ s => s == toString n || (n == 1 && s == "true") || (n == 0 && s == "false")
  let some test := slotFilter? (renderedPattern key) rule | return [a]
  let names := b.providers file
  return (matched names names.nominal? key).filterMap fun choice => do
    let word ← choice.selector?
    guard (test word)
    return {site := a.site,text := word,refs? := some [(file,word)],literal := true,tests := pins : Fixed}

private def guardedNames (b : Review) (pins : List (String × Int)) (names : TypeOperands) :=
  if pins.isEmpty then names else
  let keys : Keys := .ofList (pins.map fun (k,n) => (k,toString n))
  names.map fun _ values => values.flatMap fun a => Id.run do
    let text := if !a.text.contains '(' then a.text else
      let ts := Frame.rowTemplate (codeTokens a.site a.text)
      let tokens := computedNames (operandBooks b a.site {} ts) keys keys.contains ts
      Frame.DeclarationFamily.tokenText {path := a.site.1,tokens} (tokens.size-1)
    let tests := pins.filter fun (k,n) =>
      (n == 0 || n == 1) && (text.splitOn (marker k)).length > 1
    let fixed := tests.foldl (fun env (k,_) => env.erase k) keys
    let word := bound fixed text
    if word == a.text && tests.isEmpty then return [a]
    let fixed? := fixedArgument b a.site {} true word
    if a.emitted then return [{a with text := fixed?.elim word (·.text),tests}]
    let some v := fixed? | return []
    if !tests.isEmpty then return guardedTerms b tests v
    if (nominalMatches b.providers v).isEmpty then return []
    return [{v with literal := true,tests := pins}]

private abbrev LabelInputs := Std.HashMap String (String × Frame.CodeGroup)

/-- Test existing names against the catalog and any fixed ordinal.
    Labels from one input must agree on that ordinal, even across books. -/
private def labelRule (inputs : LabelInputs) (tests excluded : List GuardTest) (key : String) : Option SlotRule := do
  let (id,book) ← inputs[Frame.Family.unbraced key]?
  return fun seen name => book.byName[name]?.any fun n =>
    if tests.isEmpty && excluded.isEmpty && seen.isEmpty then true else
    let ordinals : List GuardTest := seen.filterMap fun (slot,other) => do
      let (prior,g) ← inputs[Frame.Family.unbraced slot]?
      let value ← g.byName[other]?
      return (prior,.inr (Int.ofNat value))
    (equalityInputs? ((id,.inr (Int.ofNat n)) :: ordinals ++ tests)).any fun values =>
      excluded.all fun (left,right) =>
        (values.lookup left).all fun lhs =>
          let rhs := match right with
            | .inl k => values.lookup k
            | .inr x => some x
          rhs != some lhs

-- A grouped statement retains its line numbers throughout static expansion.
-- Header tokens separate iterations even when an operand changes width.
-- No emitted statement means the guard excludes every operand on this row.
private def statementTypes (b : Review) (rows : Array Frame.ExpandedRow)
    (f : Frame.DeclarationFamily) (text : String) (open_ : Bool) (sites : Array Frame.RowOrigin)
    (tokens : Array Token) (headers : Nat) (scalar : Bool) (literal? : Option (Token → Bool)) :
    Option TypeOperands × Option (Observed × List IndexedRead) := Id.run do
  let mut amounts? : Option (Observed × List IndexedRead) := none
  let mut known : Option TypeOperands := none
  let mut row := #[]
  let mut tests : Std.HashMap Nat (Option (Bool × GuardTest) × List Nat) := {}
  let mut words : Std.HashMap String (List Nat) := {}
  let mut labels : Keys := {}
  let mut books : LabelInputs := {}
  for t in tokens, i in [:tokens.size] do
    if t.line ≤ headers || t.text == "<eof>" then
      unless row.isEmpty do
        let guards := tests.values
        let terms := guards.filterMap Prod.fst
        let facts := (terms.filter (·.1)).map Prod.snd
        if let some pins := equalityInputs? facts then
          let excluded := (terms.filter (!·.1)).map Prod.snd
          let rule := labelRule books facts excluded
          if scalar && (!books.isEmpty || !labels.isEmpty) && row.any (fun t => t.text == "::" || t.text == "maskof") then
            let use := SelectorUse.initializer sites #[] (fun k => books.contains k || labels.contains k)
            let (prices,fields) := openSelections b f.definitionId {} (.pure {}) row use literal? true (some rule)
            let prior := amounts?.getD ([],[])
            amounts? := some (prices ++ prior.1,fields ++ prior.2)
          let previous := known.getD {}
          let found := initializerPairs f sites (if pins.isEmpty then previous else {}) text row
            (leading := open_) (columns := guards.flatMap Prod.snd)
          -- A catalog has a bounded set of spellings. Its issued private slot
          -- can survive as a suffix, including through a copied column.
          let found := if labels.isEmpty && books.isEmpty then found else
            found.map fun _ values => values.flatMap fun a => Id.run do
              if !books.isEmpty && (holeNames a.text).all books.contains then
                if let some test := slotFilter? (renderedPattern a.text) rule then
                  let names := b.providers a.site.1
                  return (matched names names.nominal? a.text).filterMap fun ref => do
                    let text ← ref.selector?
                    guard (test text)
                    return {a with text,emitted := true,literal := true,refs? := some [(a.site.1,text)]}
              let text := bound labels a.text
              return [if text == a.text then a else {a with text,emitted := true}]
          let chosen := guardedNames b pins found
          known := some (if pins.isEmpty then found else chosen.fold (init := previous) fun out k values =>
            values.foldl (fun prior v => prior.record k v) out)
        row := #[]
      if t.text == "<indent>" && !tests.isEmpty then tests := tests.filter fun n _ => n < t.line
      if t.text == "static" then
        tests := tests.erase t.line
        let stop := Frame.Logical.Calls.through tokens.size (fun j => tokens[j]!.line == t.line) (i+1)
        let test := tokens.extract i stop
        -- The guard and the name retain the source row of each substituted
        -- cell. A fixed test has already disappeared in static expansion.
        let start := Frame.FamilyDirective.binderHead test 0 + 1
        let key := test[start]!.text
        let columns := (test.extract (start+1) test.size).toList.flatMap fun v =>
          if v.sourceLine != t.line then [v.sourceLine] else
          if words.isEmpty then [] else
          if let some prior := words[v.text]? then prior else
          -- A folded integer retains the source span of its private slot.
          let source := (rows[v.line-1]!.text.drop (v.sourceColumn-1)).take v.width
          words.getD (marker source) []
        if key == "if" then tests := tests.insert t.line (predicate? f.file rows test,columns)
        else
          words := words.insert key columns.eraseDups
          if test[start+2]?.any (·.operandName.text == "nameof") then
            let slot := rows[t.line-1]!.origin.token test[start]!.sourceColumn
            let issued := Frame.Logical.Static.labelSlot t.line
            if let .bound name _ _ := slot then
              labels := (labels.insert (Frame.Family.unbraced key) (marker name)).insert issued (marker name)
            if let some (book,ids) := Frame.StaticWord.nameOf? (test.extract (start+2) test.size) then
              let at_ := suppliedOrigin f.file sites book
              if let some group := (b.books at_.1).group? book.text then
                let key := if let #[id] := ids then Frame.Family.unbraced id.text else issued
                books := books.insert issued (key,group)
    else if t.text != "\n" then
      -- An open prefix and a computed decimal can arrive as adjacent tokens.
      if let some head := row.back? then
        if head.text.contains '{' && t.text.toNat?.isSome && head.line == t.line && head.endColumn == t.column then
          let joined := head.through t
          row := row.pop.push {joined with text := head.text ++ t.text}
          continue
      row := row.push t
  return (known,amounts?)

/-- A selected statement can also read an unrelated private literal.
    Keep the literal private only when the read still comes from that
    position, without a substitution or an earlier column supplying it. -/
private def literalBody? (file : String) (sites : Array Frame.RowOrigin)
    (headers : Nat) (text : String) : Option (Token → Bool) := Id.run do
  let ts := rejoinedTokens text (codeTokens (file,headers+1) text) true
  let written := computedSuffixes ts fun i stop =>
    some (String.join ((ts.extract (i-1) (stop+1)).toList.map (·.text)))
  let mut plain : Std.HashSet (Nat × Nat) := {}
  for i in [:written.size] do
    if i > 0 && [".","::"].contains written[i-1]!.text then continue
    let (name,label?,last) := selectorAt written i
    let field := if written[last]?.any (·.text == ".") then written[last+1]!.text else ""
    let piece := written.any (fun t => joinedQuote t.text) i last || joinedQuote field
    if !piece && (label?.isSome || indexedAt written i last) &&
        !name.contains '{' && !label?.any (·.contains '{') && !field.contains '{' then
      plain := plain.insert (written[i]!.line,written[i]!.column)
  if plain.isEmpty then return none
  return some fun (t : Token) =>
    let pos := t.toSite
    pos.sourceLine > headers && sites[pos.sourceLine-1]?.any fun row =>
      (row.token pos.sourceColumn matches .literal) &&
        plain.contains (pos.sourceLine,row.column pos.sourceColumn)

/-- Read open scalar members in the statement the lexical binder issued.
    A caller can still rename a column if a header contains an input. -/
private def issuedMembers? (b : Review) (f : Frame.DeclarationFamily) (path : CallPath)
    (line stop_ headers : Nat) (rows : Array Frame.ExpandedRow) (sites : Array Frame.RowOrigin)
    (tokens : Array Token) (multiple : Bool) : Option (Observed × Bool) := do
  let file := path.root.file
  let keys := syntaxKeys path.root
  let fixed := (rows.extract 0 headers).all fun r => (mentions keys {} r.text).isEmpty
  -- A residual prefix and the decimal suffix issued in this row arrive
  -- as adjacent tokens, on either side of the selection.
  let mut ts : Array Token := #[]
  let mut joined : List Nat := []
  for i in [:tokens.size] do
    let t := tokens[i]!
    if t.line ≤ headers || t.text == "<eof>" then continue
    if let some p := ts.back? then
      if p.text.contains '{' && Frame.Template.adjacent tokens (i-1) && t.text.toNat?.isSome then
        joined := (ts.size-1) :: joined
        ts := ts.set! (ts.size-1) {p.through t with text := p.text ++ t.text}
        continue
    ts := ts.push t
  if fixed && ts.isEmpty then return ([],true)
  let original := Core.deferredIndex fun _ =>
    let text := "\n".intercalate (f.body.extract line stop_).toList
    let ts := codeTokens (file,headers+1) text
    Frame.rowTemplate (ts.map fun t => if t.text.front == '`' then {t with role := .composed []} else t)
  let b := if multiple then {b with callPath := .pure (some {path with multiple := true})} else b
  let mut terms := []
  let mut stop := 0
  for j in [:ts.size] do
    if j < stop then continue
    let t := ts[j]!
    let (name,slot?,last) := selectorAt ts j
    guard ((!name.contains '{' || joined.contains j && slot?.isSome) && (input? keys t.text).isNone)
    if let some slot := slot? then
      let holes := if Frame.Family.bracedName slot then #[slot] else (holeNames slot).map marker
      let holes := if joined.contains j then (holeNames name).map marker ++ holes else holes
      guard (!holes.isEmpty && holes.all fun h => (input? keys h).isSome)
      let end_ := if ts[last]?.any (·.text == ".") then last+2 else last
      guard (!indexedAt ts j end_)
      let actual := ts.extract j end_
      let mut written := actual
      -- An imported operand keeps its name here, just as in a default.
      if (suppliedOrigin file sites t).1 != f.file then
        let colon := ts[last-2]!.toSite
        let at_ := sites[colon.sourceLine-1]!.column colon.sourceColumn
        let pos ← original.get.findIdx? fun k => k.text == "::" && k.line == colon.sourceLine && k.column == at_
        written := actual.set! 0 original.get[pos-1]!
      let (values,fields) := openSelections b f.definitionId {} (.pure {}) actual (.initializer sites written)
      guard fields.isEmpty
      terms := values ++ terms
      stop := end_
    else
      guard (t.text != "::")
      if indexedAt ts j last then
        guard (!(b.names (suppliedOrigin file sites t).1).tables.contains name)
  guard (!terms.isEmpty)
  -- Digits from a private alias can still vary with a captured input.
  -- Inspect the bound header's operand marks past its indentation.
  let complete := fixed && (joined.isEmpty || (rows.extract 0 headers).all fun r =>
    let pad := Frame.FamilyBody.padding r.text
    r.origin.changes.all fun e =>
      let col := e.start+1
      e.start < pad || !((r.origin.token col).operandUses r.origin col).any (suppliedOperand path.root))
  return (terms,complete)

private abbrev Keyword := String × Array String

/-- The same input can complete several keywords. Try prefixes of the
    first spelling and keep each later occurrence on that assignment. -/
private def keywordBindings (inputs : List String) (words : List Keyword)
    (all_ : Bool) : Array Frame.Substitution.Bindings :=
  match inputs with
  | [] => #[{}]
  | key :: rest => Id.run do
    let slot := marker key
    let some (first,items) := words.find? (fun word => (word.1.splitOn slot).length > 1) | return #[]
    let head := first.takeWhile (· != '{')
    let mut out := #[]
    for term in items do
      let tail := term.drop head.length
      for n in [1:tail.length+1] do
        let value := tail.take n
        let remaining : Option (List Keyword) := words.mapM fun (word,options) => do
          let text := word.replace slot value
          let options := if text.contains '{' then choices text (fun _ => options)
            else options.filter (· == text)
          guard (!options.isEmpty)
          return (text,options)
        let some terms := remaining | continue
        for keys in keywordBindings rest terms all_ do
          out := out.push (keys.insert key value)
          unless all_ do return out
    return out

private structure IterationCalls where
  nodes : Array (Invocation × CallPath)
  exact : Bool

/-- An open word can be an iteration keyword or a member separator.
    Bind it before issuing the statement and its guarded columns. -/
private def iterationCalls? (path : CallPath) (original : Thunk (Option Invocation)) (node : Invocation)
    (headers statement : Array Frame.ExpandedRow) (qualifiers : List String := []) : Option IterationCalls := do
  guard (!node.openValues.isEmpty && (!qualifiers.isEmpty || headers.any fun row => row.text.contains '{'))
  let params := path.root.parameters
  let body := headers.map (·.text)
  let mut first := 0
  let mut directives : List Keyword := []
  for j in [:body.size] do
    if j < first then continue
    let (stop,.ok tokens) := columnHeader "" 1 body j node.openValues.contains | continue
    let some i := iterationSeparator? tokens node.openValues.contains | continue
    first := stop
    for (at_,forms) in [(0,#["static"]),(1,#["for","expand"]),(i,#["in"])] do
      let word := tokens[at_]!.text
      unless forms.contains word do directives := (word,forms) :: directives
  -- An iteration word can occur inside a joined catalog or layout.
  -- Its assignment cannot also supply punctuation.
  let bound := directives.flatMap fun word => ((holeNames word.1).map marker).toList
  for key in qualifiers do
    let slot := node.use.bindings.getD key key
    if node.openValues.contains slot && !bound.contains slot then
      directives := (slot,#["::"]) :: directives
  let mut groups : List (List String × List Keyword) := []
  let mut exact := true
  for (word,forms) in directives.reverse do
    let slots := holeNames word
    guard (!slots.isEmpty)
    let options := choices word (fun _ => forms)
    let names ← slots.toList.mapM fun name => do
      let slot := marker name
      guard (node.openValues.contains slot)
      let p ← params.find? (fun p => !p.input.captured && marker p.key == slot)
      return p.key
    -- Backtrack only among words sharing inputs. An impossible
    -- inner control cannot change unrelated outer assignments.
    let (related,others) := groups.partition (fun g => names.any g.1.contains)
    let keys := (names ++ related.flatMap Prod.fst).eraseDups
    groups := (keys,(word,options) :: related.flatMap Prod.snd) :: others
  guard (!groups.isEmpty)
  let occurrences := Thunk.mk fun _ => ((headers ++ statement).flatMap fun r => holeNames r.text).toList
  -- Independent statement operands only need the union of their
  -- choices. Keep the product if a heading, computed suffix or
  -- catalog/member pair can couple different keyword inputs.
  let independent := Thunk.mk fun _ =>
    let text := "\n".intercalate (statement.map (·.text)).toList
    let slots := groups.map fun g => g.2.flatMap fun (item : Keyword) => (holeNames item.1).toList
    let headings := (headers.flatMap fun r => holeNames r.text).toList
    path.used.toList.all (fun key => groups.any (fun g => g.1.contains key)) &&
    !text.contains '[' && !Frame.FamilyDirective.invokes text.toSubstring &&
    !Frame.Logical.CodeScope.Formula.present (codeTokens ("",1) text) &&
    slots.all (fun names => names.all fun key => headings.count key == names.count key) &&
    (operandGroups text true true).all fun group =>
      let used := group.flatMap holeNames
      !(group.size == 1 && Frame.Family.bracedName group[0]!) &&
      (slots.filter (fun names => names.any used.contains)).length ≤ 1
  let mut alternatives : Array Frame.Substitution.Bindings := #[{}]
  for (inputs,words) in groups do
    let fixed := words.all fun (word,forms) =>
      forms.size == 1 && (holeNames word).toList.eraseDups.length == 1
    -- Reissue every split that can change a value, layout or filter.
    -- Independent keywords used only to open a loop need one spelling.
    let varies := !fixed &&
      let slots := words.flatMap fun (word,_) => (holeNames word).toList
      slots.any fun name => occurrences.get.count name > slots.count name
    let options := keywordBindings inputs words varies
    guard (!options.isEmpty)
    exact := exact && (fixed || varies)
    let add := fun (keys extra : Frame.Substitution.Bindings) => keys.insertMany extra.toList
    if alternatives.size > 1 && options.size > 1 && independent.get then
      let earlier := alternatives
      alternatives := (Array.range (max earlier.size options.size)).map fun i =>
        add earlier[i % earlier.size]! options[i % options.size]!
    else alternatives := alternatives.flatMap fun keys => options.map (add keys)
  let root ← original.get
  let args := params.toList.map fun p => if p.input.captured then p.key else marker p.key
  let issue : Frame.Substitution.Bindings → Option (Invocation × CallPath) := fun keys => do
    let used := keys.fold (init := path.used) fun s k _ => s.erase k
    let assigned := {path with operators := keys,used}
    let issued ← assigned.reinvoke root args
    let openValues := keys.fold (init := node.openValues) fun m key _ => m.erase (marker key)
    return ({issued with openValues},assigned)
  let mut calls := alternatives.filterMap issue
  guard (!calls.isEmpty)
  exact := exact && calls.size == alternatives.size
  -- A required separator can qualify a catalog supplied by a default.
  -- The separator's own default can introduce a second lexical read.
  if path.optional && directives.any (fun d => d.2.contains "::") then
    for keys in alternatives do
      let supplied := keys.filter fun key value => value != "::" ||
        !params.any (fun p => p.key == key && p.default?.isSome)
      let options := if supplied.size == keys.size then [keys] else [keys,supplied]
      for keys in options do
        let omitted := params.toList.reverse.takeWhile (fun p => p.default?.isSome && !keys.contains p.key)
        if omitted.isEmpty then continue
        let rest := path.used.filter fun key => !keys.contains key && !omitted.any (·.key == key)
        let assigned := {path with operators := keys,used := rest}
        let some issued := assigned.reinvoke root (args.take (args.length-omitted.length)) | continue
        calls := calls.push (issued,assigned)
  return ⟨calls,exact⟩

/-- Expose an operand before static evaluation, keeping the columns
    that identify its lexical suppliers. The binder owns earlier controls. -/
private def initializerText (text : String) (operand : Bool) :=
  let op := Frame.FamilyDirective.control? text.toSubstring.trimLeft
  if op == some "let" || operand && op.isSome then
    let offset := Frame.FamilyBody.padding text + "static ".length
    String.mk (List.replicate offset ' ') ++ text.drop offset
  else text

private def exposeInitializer (rows : Array Frame.ExpandedRow) (headers : Nat) (operand := false) :=
  rows.modify headers fun r => {r with text := initializerText r.text operand}

/-- If the caller's column name and its value survive in the same
    selection, both letters can still vary independently. -/
private def independentNames (node : Invocation) (tokens : Array Token) : Bool :=
  node.openValues.toList.any fun (cell,key) =>
    let slot := marker (Frame.Family.roleKey key)
    if cell != ambientCell slot then false else Id.run do
      for i in [:tokens.size] do
        let (root,label?,_) := selectorAt tokens i
        let some label := label? | continue
        let text := root ++ "::" ++ label
        if (text.splitOn cell).length > 1 && (text.splitOn slot).length > 1 then return true
      return false

/-- A selected catalog or member name can lose its marker during row binding. -/
private def joinedCatalog (source : String) :=
  (operandGroups source true (spelled := true)).any fun parts =>
    parts.contains "::" && parts.any (fun key => composed key || joinedQuote key)

private inductive ColumnOrigin where
  | marked | defaulted | explicit
  deriving BEq

private abbrev ColumnHeads := Std.HashMap (Nat × Nat) Bool

/-- A public name can select a private column by its written role. If
    it also renames that column, an enclosing protected cell can still
    supply the suffix. Ask the binder for those two kinds of use. -/
private def directColumns (path : CallPath) (source : String) (columns : List String) :
    Option (ColumnHeads × Array (ColumnOrigin × Invocation)) := do
  let node ← (path.marked?.getD path.call?).get
  let inputs := node.use.family.parameters.foldl (init := ({} : Frame.Substitution.Bindings)) fun m p =>
    if p.input.captured then m else
    let key := Frame.Family.roleKey p.key
    (roleSpellings key).foldl (fun s k => s.insert k key) m
  let raw ← (lex "" source 1).toOption
  let ts := rejoinedTokens source raw true
  let mut used := ({} : Std.HashSet String)
  let mut positions := ({} : ColumnHeads)
  let renamed := (columns.map Frame.Family.roleKey).filter inputs.contains
  -- An input used as a column name can take the exact spelling of
  -- a catalog in an otherwise literal statement. Replay that name.
  let mut heads := []
  for i in [:ts.size] do
    let (head,field?,last) := selectorAt ts i
    if !renamed.isEmpty && field?.isSome && (Identifier.valid head || Frame.Family.bracedName head) then
      let colon := ts[last-2]!
      positions := positions.insert (colon.line,colon.column) true
      heads := ts[i]!.text :: heads
      continue
    unless field?.isSome && (head.contains '{' || head.contains '`') &&
        !Frame.Family.bracedName head do continue
    let keys := mentions inputs {} head
    if keys.isEmpty then continue
    let colon := ts[last-2]!
    positions := positions.insert (colon.line,colon.column) (head.front == '{' || head.front == '`')
    used := keys.fold (init := used) fun s k => s.insert k
  let joined := used
  heads := heads.eraseDups
  used := if heads.isEmpty then used else used.insertMany renamed
  guard (!used.isEmpty)
  -- A receiving slot can have a different name in the public fragment.
  -- Reissue the actual public operand along the same chain of binders.
  let slots := if path.steps.isEmpty then used.toList.map fun k => (k,k) else
    node.use.family.parameters.toList.filterMap fun p => do
      let role := Frame.Family.roleKey p.key
      guard (used.contains role)
      let value ← node.use.bindings[p.key]?
      guard (node.openValues.contains value)
      return (Frame.Family.roleKey value,role)
  guard (!slots.isEmpty)
  let ids := (columns.map Frame.Family.roleKey).eraseDups
  -- A column named independently of the public inputs retains its
  -- declared spelling. A renamed column can offer every protection.
  let names := (columns.flatMap fun k =>
    if inputs.contains (Frame.Family.roleKey k) then roleSpellings k else [k,marker k]).eraseDups
  let roles := fun k =>
    let key := Frame.Family.roleKey k
    let candidates := slots.filter (·.1 == key)
    let fields := if candidates.any (fun p => joined.contains p.2) then names else []
    if candidates.any (fun p => renamed.contains p.2) then heads ++ fields else fields
  let exterior := fun k => slots.filterMap fun (key,role) =>
    if key == Frame.Family.roleKey k && ids.contains role then some (marker ("`" ++ role ++ "`")) else none
  let issued := if names.isEmpty then #[] else path.roleCalls roles exterior
  let omitted := if path.optional then path.call?.get.toList.toArray else #[]
  let marked := if positions.values.all id then #[] else #[(ColumnOrigin.marked,node)]
  return (positions,marked ++ omitted.map (.defaulted,·) ++ issued.map (.explicit,·))

/-- Match the catalog's original position, even if an earlier supplied
    operand changed the length of the emitted statement. -/
private def roleTerms (origin : ColumnOrigin) (node : Invocation) (positions : ColumnHeads)
    (columns : List Nat) (lines : Array Nat) (books : Frame.Codes) :
    Option (Array Frame.RowOrigin × Array (Array Token)) := do
  let call := node.inputCall
  let rows ← (call.rows columns lines).toOption
  let headers := rows.size - lines.size
  let rows := exposeInitializer rows headers true
  let (sites,ts,_,_) ← (issuedSpelling call.use.family.file rows headers true (some books) (some node)
    (guarded? := statementControl? call.use.family rows)).toOption
  let ts := (Frame.rowTemplate ts).map Token.operandName
  let mut out := #[]
  for i in [:ts.size] do
    let t := ts[i]!
    if t.line ≤ headers || t.text == "<eof>" then continue
    let (_,field?,stop) := selectorAt ts i
    if field?.isNone then continue
    let colon := ts[stop-2]!.toSite
    let pos := (colon.sourceLine-headers,sites[colon.sourceLine-1]!.column colon.sourceColumn)
    let some leading := positions[pos]? | continue
    if leading && origin == .defaulted && t.toSite.sourceLine > headers &&
        (sites[t.toSite.sourceLine-1]!.token t.toSite.sourceColumn matches .literal) then continue
    if leading && origin != .defaulted then
      let owner := t.toSite.sourceLine
      unless origin == .explicit && call.headers.size < owner && owner ≤ headers do continue
    let stop := if ts[stop]?.any (·.text == ".") then stop+2 else stop
    out := out.push (ts.extract i stop)
  return (sites,out)

private def hasColumnMember (columns : Bool) (text : String) :=
  (columns || text.contains '{' || text.contains '`') && Vive.Text.hasPair text ':'

private def directPrices (b : Review) (f : Frame.DeclarationFamily) (scopes : Scopes) (line : Nat)
    (loops : List Frame.Family) (stable : Bool) : Nat × Observed := Id.run do
  let empty := (line+1,([] : Observed))
  let some path := b.callPath? | return empty
  if path.closed then return empty
  let scopes := {scopes with groups := scopes.sourceRows?.getD scopes.groups}
  let loops := (scopes.at? line).elim loops (·.loops)
  let mut stop := Frame.FamilyBody.groupEnd f.body line 0 true
  let mut lines := (List.range' line (stop-line)).toArray
  -- Sibling statements see the same columns until a control, an earlier
  -- word or a private declaration changes the scope. Issue them together.
  if stable && scopes.words.isEmpty && stop == line+1 then
    let mut seen := Std.HashSet.ofList [f.body[line]!]
    for j in [stop:f.body.size] do
      let text := f.body[j]!
      if scopes.sites[j]? != scopes.sites[line]? || !hasColumnMember (!loops.isEmpty) text ||
          Frame.FamilyDirective.invokes text.toSubstring || Frame.FamilyDirective.control text.toSubstring.trimLeft ||
          Frame.FamilyBody.groupEnd f.body j 0 true != j+1 then break
      stop := j+1
      let (known,unique) := seen.containsThenInsert text
      seen := unique
      if !known then lines := lines.push j
  let source := "\n".intercalate (lines.toList.map fun i => f.body[i]!)
  let some (positions,calls) := directColumns path source (loops.flatMap (·.names.toList)) | return (stop,[])
  let some columns := Scopes.columnLines? (.pure scopes) line loops true (conditions := true) (catalogs := true) | return empty
  let columns := scopes.inputColumns f line columns
  let books := b.issuedBooks path.root.file
  let mut prices := []
  for (origin,node) in calls do
    let some (sites,groups) := roleTerms origin node positions columns lines books | continue
    for ts in groups do
      prices := (openSelections b f.definitionId {} (.pure {}) ts (.initializer sites #[])).1 ++ prices
  return (stop,prices)

/-- A marked row retains all of its guarding columns and static words.
    Only skip the statement when the binder can issue that entire row. -/
private def excludedArm (node : Invocation) (root : Frame.DeclarationFamily)
    (columns : List Nat) (line : Nat) (loops : List Frame.Family) : Bool := Id.run do
  let f := node.use.family
  unless columns.any (fun i => Frame.FamilyDirective.control? f.body[i]!.toSubstring.trimLeft == some "if") do
    return false
  let .ok rows := (node.indexedTuples loops).inputCall.rows columns #[line] | return false
  let .ok (_,ts,_,_) := issuedSpelling root.file rows (rows.size - 1) true (guarded? := some root) | return false
  return !ts.any fun t => t.line == rows.size && t.text != "<eof>"

/-- Reissue private column roles with protected caller values at this
    statement. The invocation still binds every assignment and guard. -/
private def catalogOffer? (b : Review) (path : CallPath) (invoked : Invocation)
    (inputs : Thunk Captured) (loops : List Frame.Family) (source : String) :
    Option (CatalogChoices × Thunk (List String × Frame.ExpandedRow)) := do
  guard (!loops.isEmpty && hasColumnMember false source)
  let family := invoked.inputCall.use.family
  let parameters := Thunk.mk fun _ => syntaxKeys family
  let publicInputs := Thunk.mk fun _ => syntaxKeys path.root
  let slot? := fun label => do
    guard (Frame.Family.bracedName label)
    let key ← input? parameters.get label
    guard (loops.any (·.names.contains key))
    let role ← input? invoked.use.bindings key
    -- A projected tuple carries the caller's syntax role under its
    -- private address. A marked input instead retains its braces.
    let name ← invoked.openValues[role]? <|> if Frame.Family.bracedName role then some role else none
    let slot ← input? publicInputs.get name
    guard (path.used.contains slot)
    return slot
  let ts := Frame.rowTemplate (codeTokens family.definitionId source).pop
  let selections := (List.range ts.size).flatMap fun i => Id.run do
    let (root,key?,end_) := selectorAt ts i
    let some key := key? | return []
    let label? := slot? key
    let attr? := if ts[end_]?.any (·.text == ".") then slot? ts[end_+1]!.text else none
    if label?.isNone && attr?.isNone then return []
    let some book := catalogName family.definitionId inputs.get root | return []
    let some group := (b.books book.site.1).group? book.text | return []
    let labels := label?.toList.map fun slot =>
      (slot,(memberWords group (!ts[end_]?.any (·.text == "."))).toList)
    let some attr := attr? | return labels
    let fields := (declaredFields group false).toList
    return (attr,"mask"::fields) :: labels
  guard (!selections.isEmpty)
  let project := Thunk.mk fun _ =>
    -- Share a column across repeated reads. Reissue distinct
    -- columns together so the binder retains their guards.
    let keys := (selections.map Prod.fst).eraseDups
    let actual := fun k => "`" ++ ambientCell k ++ "`"
    let cells := keys.foldr (init := [[]]) fun k rows =>
      let groups := (selections.filter (·.1 == k)).map Prod.snd
      let labels := groups.head!.filter fun n => groups.tail.all (·.contains n)
      labels.flatMap fun n => rows.map (n :: ·)
    let tuple := fun (items : List String) =>
      if let [v] := items then v else "(" ++ String.intercalate "," items ++ ")"
    let names := tuple (keys.map (marker ∘ actual))
    let row := "  static for " ++ names ++ " in [" ++ String.intercalate "," (cells.map tuple) ++ "]"
    let header := Frame.ExpandedRow.mk row {number := path.root.firstLine}
    let args := path.root.parameters.toList.map fun p =>
      if keys.contains p.key then actual p.key else if p.input.captured then p.key else marker p.key
    (args,header)
  return (selections,project)

/-- A closed call can reuse its rows when each test selects a
    whole arm independently of the caller and the loop columns. -/
private def variableConditions (f : Frame.DeclarationFamily) (scopes : Scopes)
    (sites? : Option (List Nat) := none) :=
  scopes.groups.any fun g => g.filtered && sites?.all (·.contains g.site) &&
    Frame.FamilyDirective.control? g.selector.toSubstring == some "if" &&
    (scopes.invariant? f g true).isNone

private def singleSyntax (path : CallPath) :=
  path.used.size == 1 && !path.root.parameters.any (fun p => p.input matches .capture .constant)

private def insertedList (h : Frame.ExpandedRow) :=
  h.text.contains '[' && h.origin.fragment.any fun f => !f.source.contains '['

/-- An omitted list can have cells even when a caller may replace it
    entirely. Check its marked header before fixing the field positions. -/
private def hasListColumns (root : Frame.DeclarationFamily) (issued marked : Array Frame.ExpandedRow) :=
  let hasCells := fun (row : Frame.ExpandedRow) => insertedList row &&
    let tokens := Frame.rowTemplate (codeTokens root.definitionId row.text)
    (Frame.FamilyDirective.loopInput root.file tokens).toOption.any fun (head,cursor) =>
      (TemplateDeclarations.literalRows head.fields.size cursor).isSome
  issued.zipIdx.all fun (row,i) => !insertedList row || marked[i]?.any hasCells

/-- Bind a computed body selector with its invocation's static operands.
    The header sites keep a forwarded label in its original file. -/
private def issuedBody? (b : Review) (scopes : Scopes) (line : Nat)
    (loops : List Frame.Family) (scalar typed : Bool) (inputs : Thunk Captured := .pure {})
    (readings : BodyReads := {}) (stable := false) (qualifiers : List String := []) : Option (BodyRead × BodyReads) := do
  let path ← b.callPath?
  let openRow := !path.closed && (!qualifiers.isEmpty || path.selected || !loops.isEmpty || scalar && !scopes.words.isEmpty)
  let primary := path.guarded?.getD path.call?
  let node := if openRow || typed then path.marked?.getD primary else primary
  let symbolic? := if path.multiple && (openRow || typed) then path.symbolic?.bind Thunk.get else none
  let invoked ← symbolic? <|> node.get
  let call := invoked.inputCall
  let typed := typed || scalar && call.headers.any fun row =>
    (row.text.splitOn ":=")[1]?.any fun rhs => nameApplication (fun _ => false) rhs.trim
  let family := call.use.family
  let (stop,source) := Frame.FamilyBody.group family.body line true
  let written := {scopes with groups := scopes.sourceRows?.getD scopes.groups}
  let offer? := if openRow then catalogOffer? b path invoked inputs loops source else none
  let byList := openRow && (scalar || typed) && !loops.isEmpty &&
    let lists := loopScopes written (written.sites[line]?.getD 0)
    -- A helper can receive fixed labels while a different public slot
    -- supplies its catalog. Keep an overridable label list symbolic.
    let fixed := fun (g : TemplateDeclarations.Scope) =>
      !path.supplied g.dependency && !call.use.omitted.any fun p =>
        Frame.Family.roleKey p.key == Frame.Family.roleKey g.dependency &&
          !(mentions (staticSlots family) {} p.source).isEmpty
    lists.any (fun g => (g.literalList || g.rows?.isSome) && g.dependency.front != '[') &&
      (path.selected || scalar && !path.steps.isEmpty && lists.all fixed)
  let supplied := byList || offer?.isSome
  let selected := supplied || path.closed && scalar && (path.selected ||
    (written.at? line).any (fun g => !g.loops.isEmpty) ||
    spacedMember source || (holeNames source).any fun key => (argument? inputs.get (marker key)).isSome)
  guard (typed || selected || openRow || call.headers.size != invoked.headers.size || !scopes.words.isEmpty ||
    Frame.Logical.CodeScope.Formula.present (codeTokens family.definitionId source) || scalar && joinedCatalog source)
  let scopes := if selected then written else scopes
  let loops := if selected then (scopes.at? line).elim loops (·.loops) else loops
  let select := fun catalogs => Scopes.columnLines? (.pure scopes) line loops true
    (defaults := path.selected && typed) (conditions := typed || path.closed) (catalogs := catalogs)
  -- Keep a catalog on an open path if a supplied command can use
  -- its original rows. The ordinary path keeps its previous columns.
  let catalogs := selected || typed && (scopes.at? line).any (·.filtered) &&
    (!path.closed || variableConditions family scopes)
  let available := select catalogs
  let columns ← available <|> do
    guard (!catalogs && openRow)
    select true
  let lines := (List.range' line (stop-line)).toArray
  let columns := scopes.inputColumns family line columns
  -- An unrelated operand may introduce a private word in the caller.
  -- Use its header only when the selected rows read a supplied slot.
  let call := if !scalar || invoked.inputHeaders?.isNone || !path.closed then call else
    let keys := staticKeys (placeholders family).get
    let used := columns.foldl (fun acc j =>
      mentions keys acc (Frame.FamilyBody.group family.body j true).2) (mentions keys {} source)
    let needs := family.parameters.any fun p =>
      used.contains (Frame.Family.unbraced p.key) && ((p.input matches .capture .constant) ||
        (p.input matches .text) &&
        call.use.keys[p.key]?.any (fun key => !key.marks.isEmpty))
    if needs then call else invoked.toIssuedCall
  let file := path.root.file
  let books := b.issuedBooks file
  -- Issuing a supplied list covers all its rows within this call.
  let closed := path.closed && path.selected && path.multiple
  let shared := b.pending.isEmpty && (supplied || closed && (!scalar || stable))
  -- Different catalog suppliers can offer different labels at the same site.
  let key := (line,columns,scalar,typed,offer?.elim [] Prod.fst)
  if shared then
    if let some read := readings.rows[key]? then return (read,readings)
  let keep := fun (read : BodyRead) =>
    let (_,fields,names,complete) := read
    if shared && (supplied || fields.isEmpty && names.isSome && (!scalar || complete)) then
      (read,{readings with rows := readings.rows.insert key read}) else (read,readings)
  -- A reached condition reads its operands even if it drops the arm.
  let condition := Frame.FamilyDirective.control? source.toSubstring.trimLeft == some "if"
  let qualify := !qualifiers.isEmpty
  let original := path.initial
  -- In Lean, `let rec` gives these readers compiled names. Share the
  -- same reader across the ordinary, guarded and supplied rows.
  let rec issue (assigned : CallPath) (invoked : Invocation) (rows : Array Frame.ExpandedRow)
      (slots : List String) : Option BodyRead := do
    let headers := rows.size - lines.size
    let expose := typed || condition || qualify || !path.closed && !invoked.openValues.isEmpty
    let rows := if expose then exposeInitializer rows headers (condition || qualify) else rows
    -- The binder sees each guard after substituting that row's cells.
    let guarded? := if path.closed then none else statementControl? path.root rows
    let retain := typed && guarded?.isSome && !invoked.openValues.isEmpty
    let open? := if retain then some (openStatementWords invoked rows headers)
      else if supplied then some invoked else symbolic?
    let (sites,ts,_,raw) ← (issuedSpelling file rows headers true (some books) open?
      (guarded? := guarded?) (predicates := retain)).toOption
    let ts := if supplied || qualify then ts.map fun t => ambientToken slots t.operandName else ts
    let literal? := if !scalar then none else literalBody? family.file sites headers ("\n".intercalate (family.body.extract line stop).toList)
    let (names,amounts?) := if !typed then (some {},none) else
      let spelling := reviewPieces family scopes line (initializerText source condition)
      let read := fun rows => statementTypes b rows family spelling retain
      let merge := fun (prior? extra? : Option TypeOperands) =>
        match prior?,extra? with
        | some cells,some more =>
          some (more.fold (init := cells) fun out key values =>
            values.foldl (init := out) fun m value => m.record key value)
        | _,_ => prior? <|> extra?
      let (prior?,prices?) := read rows sites ts headers scalar literal?
      let extra? : Option TypeOperands := do
        guard (prior?.isSome || !ts.any fun t => t.line > headers && t.text != "<eof>")
        guard (guarded?.isSome && (!path.multiple || prior?.isNone))
        -- A local column can bind the marked spelling to zero. The
        -- omitted word keeps the caller role needed to vary the guard.
        let project := fun (original : Invocation) => do
          let rows ← (original.inputCall.rows columns lines).toOption
          let headers := rows.size - lines.size
          let rows := exposeInitializer rows headers condition
          let open_ := openStatementWords original rows headers
          let (sites,ts,_,_) ← (issuedSpelling file rows headers true (some books) (some open_)
            (guarded? := some path.root) (predicates := true)).toOption
          (read rows sites ts headers false none).1
        let primary? := if prior?.isNone && path.optional then primary.get.bind project else none
        let protected? : Option TypeOperands := do
          -- Two protected caller columns can control the same statement.
          -- Bind them together, even when only one has an omission.
          guard (!assigned.closed && path.marked?.isSome)
          let params := path.root.parameters.toList
          -- A keyword was already bound by this iteration. A protected
          -- caller column can vary only the remaining public inputs.
          let slots := (params.filter fun p => !p.input.captured && !assigned.operators.contains p.key).map (·.key)
          let word := fun key => "`" ++ ambientCell key ++ "`"
          let env := ambientHeader path.root.firstLine (slots.map (marker ∘ word)) (slots.map (marker ∘ ambientCell))
          let args := params.map fun p => if p.input.captured then p.key else word p.key
          let root ← original.get
          let call ← assigned.reinvoke root args (some env) (some "")
          let openValues := slots.foldl (init := call.openValues) fun values key =>
            values.insert (ambientCell (marker (ambientCell key))) key
          project {call with openValues}
        merge primary? protected?
      (merge prior? extra?,prices?)
    unless scalar do return ([],[],names,false)
    let terminal := fun (ts : Array Token) => if !retain then ts else ts.filter fun t =>
      t.line > headers || !(Frame.FamilyDirective.control? rows[t.line-1]!.text.toSubstring.trimLeft matches some "if" | some "let")
    let ts := terminal ts
    let raw := terminal raw
    guard (!path.closed || !ts.any fun t => t.line > headers && t.text.contains '{')
    let use := SelectorUse.initializer sites #[]
    let selected? := if !openRow || supplied then none else
      issuedMembers? b family path line stop headers rows sites ts (loops.any (·.rows.size > 1))
    let (values,fields) := match amounts?,selected? with
      | some prices,_ => prices
      | none,some (values,_) => (values,[])
      | none,none => openSelections b family.definitionId {} (.pure {}) ts use literal? (joint := supplied)
    -- Each computed name replaces its arithmetic operands. Review the
    -- reached words in their original scopes before that replacement.
    let (more,types) := if qualify then qualifiedSelections b family path.root sites ts else ([],[])
    let mut prices := more ++ values
    if !path.closed || raw.size != ts.size then
      for i in [:raw.size] do
        unless Frame.Logical.CodeScope.Formula.opener raw i do continue
        let stop := Frame.Logical.Calls.through raw.size (fun j => raw[j]!.text != "}") (i+1)
        -- A column can deliver a label in one token. Retain its site
        -- so the same reader distinguishes equally spelled catalogs.
        let amount := (raw.extract (i+1) stop).flatMap fun t =>
          if t.text != "::" && Vive.Text.hasPair t.text ':' then
            (codeTokens family.definitionId t.text).pop.map fun part => t.toSite.token part.text
          else #[t]
        prices := (openSelections b family.definitionId {} (.pure {}) amount use).1 ++ prices
    let complete := amounts?.isSome || (if supplied then !independentNames invoked ts else selected?.elim path.closed Prod.snd)
    return (prices,types ++ fields,names,complete)
  -- One keyword or column assignment can spell a nonexistent type
  -- while another selects a layout. Keep the reached rows together.
  let resolvedLayouts := fun (names : Option TypeOperands) =>
    if !typed then names else names.map fun choices =>
      choices.map fun _ refs =>
        let resolved := refs.filter fun a => !(nominalMatches b.providers a).isEmpty
        if resolved.isEmpty then refs else resolved
  let rec suppliedRows (path : CallPath) (concrete? : Option Invocation) (exact : Bool) : Option BodyRead := do
    -- Omitting a syntax word must still test each supplied tuple.
    let root ← concrete? <|> if symbolic?.isNone then path.call?.get else
      original.get.bind path.issueFrom <|> path.call?.get
    let rows ← (root.inputCall.rows columns lines).toOption
    let ordinary := issue path root rows []
    if path.fixedSyntax then
      let (values,fields,names,_) ← ordinary <|> do
        let headers := rows.extract 0 (rows.size - lines.size)
        let (call,slots) ← path.ambient? headers
        let rows ← (call.rows columns lines).toOption
        issue path root rows slots
      return (values,fields,names,exact)
    if excludedArm invoked path.root columns line loops then return ([],[],none,true)
    let receiver := rows.extract root.inputCall.headers.size (rows.size - lines.size)
    let calls := if byList then path.listCalls (node.get.getD invoked) receiver else #[]
    let calls := offer?.elim calls fun offer =>
      let (args,header) := offer.2.get
      (original.get.bind fun top => path.reinvoke top args (some header) (some "")).elim calls calls.push
    let calls := symbolic?.elim calls calls.push
    let mut names := ordinary.elim (some {}) (·.2.2.1)
    let mut complete := exact && singleSyntax path
    let mut prices := ordinary.elim [] (·.1)
    let mut fields := ordinary.elim [] (·.2.1)
    let mut emitted := ordinary.isSome
    for node in calls do
      let .ok rows := node.inputCall.rows columns lines | continue
      let some (values,types,chosen?,fixed) := issue path node rows [] | continue
      if typed then
        names := chosen?.elim names fun chosen => some <|
          chosen.fold (init := names.getD {}) fun found key refs =>
            refs.foldl (fun acc ref => TypeOperands.record acc key ref) found
      complete := complete && fixed
      prices := values ++ prices
      fields := types ++ fields
      emitted := true
    guard emitted
    -- An omitted input cannot decide an open arm. Only skip the
    -- lexical fallback if the compiler also drops the marked row.
    if !complete && prices.isEmpty && fields.isEmpty &&
        columns.any (fun i => Frame.FamilyDirective.control? family.body[i]!.toSubstring.trimLeft == some "if") then
      if let .ok marked := call.rows columns lines then
        let headers := marked.size - lines.size
        if let .ok (_,ts,_,_) := issuedSpelling file marked headers true (some books) (some invoked)
            (guarded? := some path.root) then
          complete := !ts.any (fun t => t.line > headers && t.text != "<eof>")
    -- A caller can supply a longer collection. Its representative
    -- row cannot settle which prices a later ordinal selects.
    let openIndex := scalar && loops.any (openOrdinal b.supplied)
    return (prices,fields,resolvedLayouts names,complete && !openIndex)

  let rows? := if supplied && invoked.openValues.isEmpty then none else (call.rows columns lines).toOption
  let controls? := if !openRow then none else rows?.bind fun rows =>
    let first := rows.size - lines.size
    iterationCalls? path original invoked (rows.extract 0 first) (rows.extract first rows.size) qualifiers
  if let some controls := controls? then
    let mut ready := true
    let mut prices := []
    let mut indexes := []
    let mut layouts : Option TypeOperands := none
    let mut emitted := false
    for (node,assigned) in controls.nodes do
      let read? : Option BodyRead := do
        if supplied then
          suppliedRows assigned (if assigned.closed then some node else none) controls.exact
        else
          let rows ← (node.inputCall.rows columns lines).toOption
          issue assigned node rows []
      let some (values,fields,names,done_) := read? |
        ready := false
        continue
      emitted := true
      ready := ready && (done_ || controls.exact && assigned.closed)
      prices := values ++ prices
      indexes := fields ++ indexes
      if let some names := names then
        layouts := some <| names.fold (init := layouts.getD {}) fun m k items =>
          m.insert k (m.getD k [] ++ items)
    if emitted then return keep (prices,indexes,resolvedLayouts layouts,ready)
  guard available.isSome
  if supplied then return keep (← suppliedRows path none true)
  return keep (← issue path invoked (← rows?) [])

private def fragmentPlace (f : Frame.DeclarationFamily) (places : Thunk (Array LivePlaces))
    (i : Nat) (root : String) :=
  let key := root.takeWhile (· != '{')
  if !key.isEmpty && !f.locals.keys.contains key then false else
  let names := places.get[i]!.names
  names.contains key || names.contains root

private def visibleTypes (f : Frame.DeclarationFamily) (b : Review) (scopes : Scopes)
    (links : Thunk Links) (inputs : Thunk Keys) (issued : Thunk TypeOperands)
    (owners : Thunk (Thunk Links × Array OperandScope)) (scope : Thunk Captured) (index : Nat) :
    Option (Thunk Captured × TypeOperands × Option TypeColumns) := Id.run do
  -- Index columns in lexical order, just as for a selected call.
  -- Literal rows can forward a supplied name. A supplied collection
  -- instead owns its cells, including aliases from the supplying file.
  -- A named catalog owns its cells. A guard must first select
  -- the contributing rows through the statement binder.
  let catalog := fun (g : TemplateDeclarations.Scope) =>
    (!scopes.groups[index]!.filtered || b.callPath?.any (·.closed)) && !g.literalList && g.rows?.isSome
  let groups := loopScopes scopes index
  let loops := groups.filterMap fun g => g.loops.head?.map fun l =>
    if catalog g ||
        (argument? scope.get g.dependency).any (fun a => a.text.front == '[') ||
        l.rows.isEmpty && (input? inputs.get g.dependency).isSome then
      {l with argument? := some g.dependency} else
    if g.dependency.front != '[' || scopes.groups[g.parent]!.selected?.isNone then l else
    -- A caller can name an earlier column after a later cell. Resolve
    -- every cell in that row with the same header assignment.
    let rows := l.rows.flatMap fun row => Id.run do
      let some choice := (scopes.groups[g.parent]!.matching? #[] true (exact := row)).bind List.head?
        | return #[row]
      return #[row] ++ choice.rows.map fun values =>
        let keys := Frame.Substitution.environment choice.names values
        row.map fun word => keys.getD word word
    {l with rows}
  let copies := followedColumns links loops
  let (words,regions,_) := if let some columns := statementRows f scope.get loops then columns copies [] else
    indexColumns loops (markers scope.get) id id copies
  let read := fun (env : TypeOperands) (paired : TypeRows) (term operand : String) =>
    (typeRoots [(bitsOwner? term).getD term] env.contains).flatMap fun name =>
      -- An input's column can supply a lexical type. An unrelated
      -- private column alone does not expose its literal cells.
      if !name.contains '{' && !env.contains name && !scope.get.contains name then
        let refs? := if (input? inputs.get operand).isSome then none else some []
        [({site := f.definitionId,text := name,literal := true,refs?} : Fixed)]
      else typeWords f.definitionId env name (some ({},regions,env,paired))
  let selected := selectedSlot? f.definitionId scope.get loops
  let mut bindings := issued.get.filterMap fun key values =>
    if let some a := argument? scope.get key then some ((selected {} a.text).getD values) else
    if values.any (fun a => a.emitted || a.openWord) then some values else none
  let mut paired : TypeRows := []
  for l in regions.reverse, group in groups.reverse do
    let prior := bindings
    let earlier := paired
    let mut cells := []
    let source? := l.argument?.bind (argument? scope.get) <|>
      if catalog group then
        some {site := f.definitionId,text := group.dependency,literal := true}
      else none
    let tuple? := source?.bind fun _ => (input? owners.get.1.get group.dependency).bind Link.tuple?
    let mixed? := tuple?.bind fun (i,text) => mixedCells? group owners.get.2 i text f.definitionId scope.get
    let rows := if source?.isSome then (group.loops.headD l).rows else l.rows
    let fixed := source?.any (·.literal) && !group.loops.head?.any (openOrdinal links.get)
    for key in l.names, j in [:l.names.size] do
      -- A required or replaceable list can supply a cell without a
      -- sample row. Every copy of the column shares its open slot.
      if rows.isEmpty && l.argument?.isSome && source?.all (!·.literal) then
        bindings := bindings.insert key [{site := f.definitionId,text := key,emitted := true,refs? := some []}]
        continue
      let values := rows.mapIdx fun i row =>
        let cell := row[j]!
        if let some (o,cells,ordinal) := mixed? then
          if j < ordinal then [] else
          let text := cells[i]![j-ordinal]!
          let key := leadingName text
          let each? := if (argument? o.early key).any (fun a => !a.literal && a.text == key)
            then selected o.early text else none
          -- The projected row already binds fixed cells. Recover each
          -- component's supplier without undoing that substitution.
          let fixed? := (fixedArgument b o.family.definitionId o.early true text).map fun a =>
            if a.literal && source?.any (·.literal) && cell != text then {a with text := cell} else a
          each?.getD fixed?.toList
        else if let some arg := source? then [({site := arg.site,text := cell,literal := fixed} : Fixed)]
        else read prior earlier cell (group.loops.headD l).names[j]!
      if key != "_" && source?.isSome then cells := (key,values) :: cells
      bindings := bindings.insert key values.toList.flatten.eraseDups
    unless cells.isEmpty do
      -- Replacing a list changes the supplier of its leading column.
      -- At that supplier's own row, fixed siblings keep their spelling.
      let closed : Thunk (String → Nat → Bool) := Core.deferredIndex fun _ => Id.run do
        let source? : Option (Origin × Thunk Keys × String) := match tuple? with
          | some (i,text) => owners.get.2[i]?.map fun (o : OperandScope) => (o.family.definitionId,o.inputs,text)
          | none => ((f.parameters.find? (fun (p : Frame.TemplateFormal) => p.key == group.dependency)).bind (·.default?)).map
              fun text => (f.definitionId,inputs,text)
        let some (home,params,text) := source? | return fun _ _ => false
        unless text.front == '[' do return fun _ _ => false
        let fixed := fun text => (mentions params.get {} text).isEmpty
        if fixed text then return fun _ _ => true
        let some (rows,skip) := writtenCells? group home text | return fun _ _ => false
        return fun k i => (l.names.findIdx? (· == k)).any fun j =>
          j ≥ skip && (rows[i]?.bind (·[j - skip]?)).any fixed
      paired := (closed,cells) :: paired
  let typed := words.map fun operand key => read bindings paired key operand
  if typed.values.all List.isEmpty then return none
  return some (Thunk.pure (words.map fun _ key => argument? scope.get key),typed,some (words,regions,bindings,paired))

/-- The checked invocation names the roles before interpolation. An
    omitted selector sees only earlier inputs at its issuing site. -/
private def memberAmounts (view : Review) (site : Origin) (args : Captured)
    (root name : String) (observed? : Option Observed) : MemberAmount := Id.run do
  let (key,field) := (Identifier.qualified name).getD (name,"")
  let marked := Core.deferredIndex fun _ => view.issuedBindings? site
  let issued := fun k => marked.get.bind fun row => input? row k
  let role := fun k => ((issued k).filter (·.contains '{')).getD k
  let amount := fun cells => (⟨site,role key,role field,cells⟩ : MemberAmount)
  -- A column cell can carry a dotted name. Only a free syntax
  -- operand can supply the wildcard and its length selector together.
  let count := field.isEmpty && !view.columnNames.get.contains (role key)
  if let some readings := observed? then
    let cells := readings.filterMap fun (ts,n) => do
      let (_,member) ← Source.memberParts? (String.join (ts.toList.map (·.text)))
      if field.isEmpty && key.contains '{' then
        guard (member != "*.len" || count)
        return ((member,""),toString n)
      let (member,attr) := (Identifier.qualified member).getD (member,"")
      guard (Identifier.valid member true || member == key)
      guard (attr == field || !attr.isEmpty && (choices field fun _ => #[attr]).contains attr)
      return ((member,attr),toString n)
    return amount cells.eraseDups
  let resolve := fun name =>
    match (input? args name).join with
    | none => if !name.contains '{' then name else
        renderedPattern (bound (nameParts args (literals args)) name)
    | some v =>
      let part? := if name.front == '{' then v.spelling?.bind (spellingPart? v) else none
      renderedPattern (part?.elim v.text Prod.snd)
  let book := resolve root
  let label := resolve key
  let attr := if field.isEmpty then "" else resolve field
  if book.contains '{' then
    let suffix := if field.isEmpty then "" else "." ++ attr
    return amount [((label,attr),book ++ "::" ++ label ++ suffix)]
  let home := ((input? args root).join.map (·.site)).getD site
  let codes := view.books home.1
  let some group := codes.group? book | return amount []
  -- Renaming a private column can bind an otherwise literal name.
  -- Keep both the supplied row and the checked literal assignment.
  let offered := fun key word available =>
    let names := choices word available
    match issued key with
    | some v => if Identifier.valid v true && !names.contains v then names.push v else names
    | none => names
  let suffixes := fun _ : Unit => #["mask"] ++ declaredFields group false
  let labels := offered key label fun _ =>
    let words := memberWords group attr.isEmpty
    if count then words.push "*.len" else words
  let fields := if attr.isEmpty then #[""] else offered field attr suffixes
  let at_ := (Site.atPosition home.2 1).token book
  let cells := fields.toList.flatMap fun col =>
    labels.toList.filterMap fun m => do
      let (member,field) := if col.isEmpty then (Identifier.qualified m).getD (m,"") else (m,col)
      let read? := if field.isEmpty then some Frame.CodeRead.ordinal else
        if field == "len" && member == "*" then some .count else Frame.CodeRead.suffix? codes book field
      let n ← scalar? codes at_ ⟨book,member,0,← read?⟩
      return ((m,col),toString n)
  return amount cells

private def Link.amountTerm? (value : Link) : Option Amount :=
  value.amount? <|>
    if !value.argument && value.text.toNat?.isSome then some [.word value.text] else none

/-- Assemble an arithmetic argument at its issuing site. Substitution
    preserves the original parentheses, including at later calls. -/
private def issueAmount? (view : Review) (args : Captured) (a : Fixed)
    (link : Link) (word : String) (defaulted : Bool)
    (inputs : Links) (observed : Observed := []) : Option Amount := do
  guard (!a.emitted)
  let ts := Frame.rowTemplate (codeTokens a.site word).pop
  let mut parts : Array AmountPart := #[]
  let mut through := 0
  let mut selected := false
  for t in ts, i in [:ts.size] do
    if i < through then continue
    if let some ref := Frame.CodeLabel.written? t.text ts (i+1) 2 then
      let stop := i+1+ref.extra
      through := if ts[stop]?.any (·.text == ".") then stop+2 else stop
      let name := String.join ((ts.extract i through).toList.map (·.text))
      let (book,key) ← Source.memberParts? name
      -- Two catalogs with the same displayed name can have different
      -- issuers. The checked token position distinguishes their reads.
      let values := observed.filter fun (ts,_) => ts[0]!.column == t.column
      if link.argument then
        guard ((input? inputs book).isNone && ((view.books a.site.1).group? book).isSome)
      let bound := defaulted || link.argument && values.isEmpty
      if !bound && values.isEmpty then
        guard (a.text.contains ':' || (a.text.contains '.' && !a.text.contains '{'))
      let reads? := if bound then none else some values
      let price := memberAmounts view a.site args book key reads?
      parts := parts.push (.member price)
      selected := true
    else if let some sub := (input? inputs t.text).bind Link.amountTerm? then
      parts := parts ++ sub.toArray
      selected := true
    else
      parts := parts.push (.word t.text)
  guard selected
  return parts.toList

private abbrev AmountRoles := List ((Origin × String) × String)

/-- Join on the issuing roles, keeping the observed member and field
    together. Occurrences of the same role agree across books. -/
private def AmountRoles.assign? (r : AmountRoles) (site : Origin) (key value : String) : Option AmountRoles :=
  match r.lookup (site,key) with
  | some prior => if prior == value then some r else none
  | none => some (((site,key),value)::r)

private def amountChoices (parts : Amount) (roles : AmountRoles) : List (AmountRoles × String) :=
  parts.foldl (init := [(roles,"")]) fun rows part =>
    match part with
    | .word text => rows.map fun (r,s) => (r,s ++ text)
    | .member p =>
      rows.flatMap fun (r,s) => p.cells.filterMap fun ((label,field),text) => do
        let r ← r.assign? p.site p.label label
        let r ← r.assign? p.site p.field field
        return (r,s ++ text)

private def amountRows (view : Review) (args : Captured) (keys : List String)
    (name : String) : List (Captured × String) :=
  let rows := keys.foldl (init := [(([] : AmountRoles),args,name)]) fun rows k => Id.run do
    let some link := view.supplied[k]? | return rows
    let some a := args[k]?.join | return rows
    let some parts := link.amount? | return rows
    if link.argument then return rows
    return rows.flatMap fun (roles,known,term) =>
      (amountChoices parts roles).map fun (selected,text) =>
        let value := if text.contains ':' || text.toNat?.isSome then term else
          bound (({} : Keys).insert k text) term
        (selected,known.insert k (some {a with text,literal := true}),value)
  rows.map Prod.snd

private def completedTypes (f : Frame.DeclarationFamily) (view : Review) (inputs : Thunk Keys)
    (scope : Thunk Captured) (loops : List Frame.Family) (text : String)
    (typed names : TypeOperands) (columns? : Option TypeColumns) : TypeOperands := Id.run do
  let mut typed := typed
  let mut tokens := initializerNames text (Frame.rowTemplate (codeTokens f.definitionId text).pop)
  let written := tokens.size
  if (loops.isEmpty || !names.isEmpty) && text.contains '.' then
    for i in [2:tokens.size] do
      if let some path := qualifiedPiece? tokens i then
        if loops.isEmpty || names.contains path then tokens := tokens.push {tokens[i]! with text := path}
  for t in tokens, i in [:tokens.size] do
    let name := t.text
    let stem := name.takeWhile (· != '{')
    -- An unrelated static guard can emit a whole private cell. Its
    -- spelling still belongs to the implementation.
    let privateCell := Frame.Family.bracedName name && (input? typed name).any (fun cells =>
      !cells.isEmpty && cells.all (fun a => a.literal && a.refs?.any List.isEmpty))
    if privateCell || stem == name then
      let selected := (names.getD name []).filter (·.literal)
      if !selected.isEmpty then typed := typed.insert name selected
      continue
    let outerSlot := fun key => !rowReads loops (marker key)
    let arithmetic := if !name.contains '(' then [] else
      (mentions inputs.get {} name).toList.filter outerSlot
    let read := fun (env : Thunk Captured) term =>
      (amountRows view env.get arithmetic term).filterMap fun (row,value) => fixedArgument view f.definitionId row true value
    if let some values := names[name]? then
      -- Qualified members follow the order of their lexical rows.
      let values := if i < written then values else values.reverse
      -- A closed projection includes all invocations of this site.
      -- Keep the issued cells also supplied on this invocation.
      let values := if values.tail.isEmpty || columns?.isNone || !view.callPath?.any (·.closed) then values else
        let cells := typeWords f.definitionId typed name columns?
        if cells.isEmpty || !cells.all (·.literal) then values else
        let matching := values.filter fun v => cells.any fun c => c.text == v.text && c.site.1 == v.site.1
        if matching.isEmpty then values else matching
      -- The statement was issued with one public assignment.
      -- A hole supplied from outside this row can take another.
      -- A local column can still supply the rest of that name.
      let fixed := values.all fun a => a.literal && !a.text.contains '{'
      let offered := view.callPath?.any (!·.closed) &&
        (!fixed && arithmetic.any (fun k => (input? scope.get k).isSome) || (holeNames name).any fun key =>
          let slot := marker key
          let word := (input? typed slot).any (·.all (·.openWord))
          -- A replacement list can put another label at this index.
          -- It owns the whole name only when it supplies the prefix.
          -- A local word or an enclosing row can supply that prefix.
          loops.any (fun l => openOrdinal view.supplied l && rowReads [l] slot &&
            (!stem.isEmpty || !rowReads [l] (leadingName name))) ||
            (argument? scope.get slot).isSome && outerSlot key && !(fixed && word))
      let chosen := values.map fun a =>
        if !a.emitted || a.literal && !a.text.contains '{' then [a] else
        let terms := typeWords f.definitionId typed a.text columns?
        if a.tests.isEmpty then terms else terms.flatMap (guardedTerms view a.tests)
      let completed := values.all fun a =>
        let words : Keys := .ofList (a.tests.map fun (k,n) => (k,toString n))
        a.emitted && !((bound words a.text).drop 1).contains '{'
      let values := chosen.flatten
      let selected := values.filter fun a => !(nominalMatches view.providers a).isEmpty
      -- A spelling without a local provider cannot erase the choices
      -- reached on the other rows. Keep the fallback for that row.
      unless selected.isEmpty do
        let whole := chosen.all (!·.isEmpty) && selected.length == values.length
        let values := if completed || whole && !offered then selected else
          -- Resolve a computed suffix before looking up its shape.
          let existing := if name.contains '(' then [] else typeWords f.definitionId typed name columns?
          let choices := if existing.isEmpty then fromLoops read scope loops name else existing
          (selected ++ choices).eraseDups
        typed := typed.insert name values
        continue
    -- Without an issued row the spelling still determines its module.
    let stem := if i < written then stem else Text.before stem '.'
    if i ≥ written && loops.isEmpty && stem.isEmpty then
      let values := typeWords f.definitionId typed name columns?
      if !values.isEmpty then typed := typed.insert name values
      continue
    unless Identifier.valid stem && !scope.get.contains stem && !loops.any (·.names.contains stem) do continue
    -- A supplied column can complete this name together with a copy.
    if !name.contains '(' && !(typeWords f.definitionId typed name columns?).isEmpty then continue
    typed := typed.insert name (fromLoops read scope loops name)
  return typed

/-- Read the original row before substituting independent operand slots.
    A name can reach a layout later. An expression carries it to the
    first use of its value. -/
@[noinline] private def operandTypes (f : Frame.DeclarationFamily) (b : Review)
    (selectors : Thunk Scopes) (inputs : Thunk Keys) (loops : List Frame.Family)
    (keys : Captured) (operands : List Operand) (j : Nat) (links route : Thunk Links)
    (tuples : Array OperandScope) (places : Thunk (Array LivePlaces)) :
    Std.HashMap String TypeOperand :=
  let visible := Core.deferredIndex fun _ =>
    let args := Thunk.pure keys
    let issued := Core.deferredIndex fun _ => syntaxOperands f b args
    if loops.isEmpty then some (args,issued.get,none) else
    selectors.get.sites[j]?.bind (visibleTypes f b selectors.get links inputs issued (.pure (route,tuples)) args)
  let names := Core.deferredIndex fun _ =>
    (issuedBody? b selectors.get j loops false true (.pure keys)).elim (some ({} : TypeOperands)) fun ((_,_,v,_),_) => v
  Std.HashMap.ofList (operands.filterMap fun p => do
    let raw := operandText p
    let raw := if raw.contains '`' then reviewPieces f selectors.get j raw else raw
    let reads := raw.contains '.' || raw.contains '<' && raw.contains '('
    -- A supplied static name in a list keeps the issuer of that
    -- word even when the next helper takes the column as syntax.
    if !reads && !omitted p && !p.input.captured && !tuples.isEmpty && !loops.isEmpty &&
        (Frame.Family.bracedName raw || loops.any (·.names.contains raw)) then
      let (_,env,slots) ← visible.get
      let [a] := typeWords f.definitionId env raw slots | none
      guard a.openWord
      return (p.key,.word a)
    guard (!omitted p && raw.front != '[' && (reads || !p.input.captured && !raw.contains '<' && composed raw))
    let guarded := !loops.isEmpty && selectors.get.groups.any (·.filtered) &&
      (!b.callPath?.any (·.closed) || variableConditions f selectors.get)
    let complete := guarded || raw.contains '{' &&
      (!selectors.get.words.isEmpty ||
        raw.contains '(' && Frame.Logical.CodeScope.Formula.present (codeTokens f.definitionId raw))
    guard (reads || !loops.isEmpty || complete)
    let localName := fun word => f.statements && fragmentPlace f places j word
    if !reads then
      if localName raw then return (p.key,.name [])
      -- An empty private traversal cannot supply an operand. An
      -- unfilled public list can still select names at the call.
      if loops.any (·.rows.isEmpty) && (loopScopes selectors.get selectors.get.sites[j]!).any emptyRows then
        return (p.key,.name [])
    let row := (reads || complete) && !loops.isEmpty && raw.contains '{'
    let (scope,linked,slots) ← visible.get <|> if complete then some (.pure keys,{},none) else none
    -- A supplied list can bind a caller word and a fixed sibling in
    -- the same row. Keep its linked alternatives beside the issued
    -- choice. A closed row uses the issued cells and their guards.
    let offered := row && b.callPath?.any (!·.closed) &&
      slots.any (fun (_,_,_,cells) => !cells.isEmpty)
    let some selected := if complete then names.get else some ({} : TypeOperands)
      | return (p.key, if reads then .value [] [] else .name [])
    let env := if complete then completedTypes f b inputs scope loops raw linked selected slots else linked
    let read := fun name =>
      let values := typeWords f.definitionId env name slots
      if !offered then values else
      -- An issued guard settles the literal cells. The caller can
      -- still bind a nonliteral column through a different spelling.
      let alternatives := if complete then (typeWords f.definitionId linked name slots).filter (!·.literal) else
        (names.get.bind (·[name]?)).getD []
      (values ++ alternatives).eraseDups
    if reads then
      let view := {b with place := fun key name => localName key || b.place key name}
      let roots := layoutTypes view f loops scope raw {} (issued := env)
      let selected := roots.flatMap fun root => (read root.key).flatMap (offeredTypes b env)
      guard (!selected.isEmpty)
      let literal := if p.input.captured then [] else roots.filterMap fun root => do
        guard (!root.key.contains '{' && (input? env root.key).isNone)
        let key ← (b.providers f.file).nominal? root.key
        return ({key} : TypeSelection)
      return (p.key,.value selected literal)
    guard (complete || slots.any fun (_,regions,_,_) => regions.any (·.argument?.isSome))
    let names := read raw
    guard (!names.isEmpty)
    return (p.key,.name (names.flatMap (·.refs))))

private def propertyScope (f : Frame.DeclarationFamily) (args : Captured) (links : Thunk Links) :=
  Core.deferredIndex fun _ =>
    let fixed := (literals args).filter fun k _ => !(input? links.get k).any (·.argument)
    (placeholders f).get.insertMany fixed.toList

private def selectedTypes (args : Captured) :=
  args.values.any fun a => a.any (·.refs?.isSome)

private def propertyInputs (links : Links) : Keys :=
  links.filterMap fun k a => if a.expression?.isSome && !a.layouts.isEmpty then some k else none

private def boundDefaults? (b : Review) (path : CallPath) (slot : String) (n : Nat) : Option IssuedDefaults := do
  let source ← path.initial.get
  let values := path.root.parameters.toList.map fun p =>
    if p.key == slot then toString n else if p.input.captured then p.key else marker p.key
  let call ← path.reinvoke source values none (some slot) true
  issuedInitializers? b.issuedBooks {path with used := path.used.erase slot,call? := .pure (some call)}

/-- A guard can constrain the ordinal of a protected name. Only a
    captured constant keeps its value beside another operator.
    Unrestricted syntax can change the comparison itself. -/
private def guardedDefaults? (b : Review) (args : Captured) (text : String) : Option IssuedDefaults := do
  let path ← b.callPath?
  guard (!path.tests.isEmpty && !path.defaultWords.isEmpty)
  let mut complex := false
  for k in holeNames text do
    let key := marker k
    let some input := path.defaultWords.lookup key | continue
    if input.isNone then complex := true
    let some (slot,labels) := input | continue
    unless staticInput path slot do continue
    let some label := (input? args key).join | continue
    let some (_,n) := labels.find? (·.1 == label.text) | continue
    for (name,check) in path.tests do
      unless name == slot do continue
      if let some (i,equal) := check.bind (·.get) then
        if (n == i) != equal then return {inactive := true}
      else if (boundDefaults? b path slot n).any (·.inactive) then
        return {inactive := true}
  guard complex
  let (slot,n) ← path.tests.findSome? fun (slot,check) => do
    guard (staticInput path slot && path.tests.all (·.1 == slot))
    let (n,true) ← (← check).get | none
    return (slot,n)
  let issued ← boundDefaults? b path slot n
  guard (issued.inactive || (issued.defaults[text]?).any fun rows =>
    rows.all fun row => row.tokens.all fun t => !t.text.contains '{')
  return issued

private def templateConstants (f : Frame.DeclarationFamily) (b : Review) (scope : Thunk Captured)
    (passed : Captured := {}) (usesDefault : Nat → Bool := fun _ => true)
    (decls? : Option Reads := none) (outer? : Option Projection := none)
    (enclosing : Captured := {}) (issued := Core.deferredIndex fun _ => syntaxOperands f b scope)
    (owners : Thunk (Thunk Links × Array OperandScope) := .pure (.pure {},#[]))
    (readings : BodyReads := {})
    (reached? : Thunk Scopes → Nat → List Frame.Family → Option (Array Bool) := fun _ _ _ => none) :
    CatalogReads × BodyReads := Id.run do
  let links := Thunk.mk fun _ => if b.supplied.isEmpty then argumentLinks f else b.supplied
  let inputs := Thunk.mk fun _ => syntaxKeys f
  -- Catalog expansion has only built-in types. A separate statement
  -- visit reviews nominal uses in a delegated procedure body.
  let bodyTypes := !f.statements || outer?.all (·.origin == f.definitionId)
  let body := if bodyTypes then b else {b with hasTypes := .pure false}
  let workers := Core.deferredIndex fun _ => Id.run do
    let mut uses : Std.HashMap String (List LayoutScope) := {}
    let some r := decls? | return uses
    let worker := layoutScopes f b scope outer? r.headers
    for text in f.body, j in [:f.body.size] do
      let h := worker[j]!
      for key in mentions inputs.get {} text do
        let prev := uses.getD key []
        unless prev.head?.any (·.site? == h.site?) do uses := uses.insert key (h :: prev)
    return uses
  let types := operandReads b f.definitionId (lexicalInputs f [] scope).1
  -- A caller's catalog can spell any complete lexical name. Keep
  -- those dependencies on the template without adding hypothetical calls.
  let openName := decls?.any fun r => r.openNames.any fun (site,key) =>
    site == f.definitionId && r.scopes.rebound.contains key
  let available : CatalogReads := if !openName then {} else
    let v := b.names f.file
    let names := (v.nominals.keys ++ v.codes.keys ++ v.tables.keys).mergeSort (· ≤ ·)
    let source := "(" ++ ",".intercalate names ++ ")"
    let tokens := codeTokens f.definitionId source
    expressionReads f b {} (.pure {}) (.pure {}) [] true source (operands? := some {path := f.file,tokens})
  let mut providers : Std.HashMap String Nat := {}
  let mut originals : Std.HashSet Nat := {}
  let mut reads := available.direct
  let mut columnTypes := available.columnTypes ++ (decls?.elim [] (·.rowInputs)).filter (·.traversal?.any (·.site == f.definitionId))
  let selectAt := fun joint origin use view (args : Thunk Captured) text =>
    let ts := codeTokens origin text
    let terms := Review.selectorTokens view args text ts
    openSelections view origin (literals args.get) args terms use (joint := joint)
  -- The guard report may omit scopes without calls. Loop bindings there
  -- still distinguish private, fixed labels from a caller's choices.
  let price := selectorPrice links
  let hasSelector := hasSelector f price (indexedInputs b f scope) scope
  let shadows? := placeShadows? f
  let mut bodies := readings
  let mut reached := []
  let properties := propertyInputs b.supplied
  let mut valueReads : Std.HashSet String := {}
  let separators := statementTargets f b inputs
  if !properties.isEmpty || f.body.any (fun text => hasSelector text || readsType issued text || !(separators text).isEmpty) then
    let scopes := (decls?.map (·.scopes)).getD {}
    let selected := !properties.isEmpty || !b.supplied.isEmpty && selectedTypes scope.get
    let identity := if selected then propertyScope f scope.get links else placeholders f
    let scopes := if f.statements && !scopes.sites.isEmpty && !selected then scopes else
      (scopedSelectors f b scope.get identity outer? (workerBodies := true)
        (links? := some links) (tuples := owners.get.2)).get
    let sites := Core.deferredIndex fun _ =>
      columnSources f.definitionId scopes scope.get owners.get.1 owners.get.2
    let margins := workerMargins f scopes links
    let places := Core.deferredIndex fun _ => workerPlaces f scopes margins
    let supplied := Core.deferredIndex fun _ => scope.get.values.any (·.isSome)
    let visible := visibleTypes f b scopes links inputs issued owners
    let active := Core.deferredIndex fun _ => scopes.groups.mapIdx fun k _ => Thunk.mk fun _ => visible scope k
    let marked := Core.deferredIndex fun _ => priceHoles f scopes
    let stable := f.statements && shadows?.isNone && (scopes.catalogs f.body.size true).isEmpty
    let guarded := scopes.groups.any (·.filtered)
    let labelled := Core.deferredIndex fun _ => scopes.words.values.any fun words =>
      words.any fun (_,_,term) => nameApplication (fun _ => false) term
    let mut issuers : Issuers := {}
    let mut nextPrice := 0
    let mut seen : Std.HashMap (Nat × String) Nat := {}
    let mut next := 0
    for text in f.body, i in [:f.body.size] do
      if i < next then continue
      -- A continued argument still belongs to the receiving helper.
      let call := Frame.FamilyDirective.invokes text.toSubstring
      let (stop,text) := if call then Frame.FamilyBody.group f.body i f.statements else (i+1,text)
      next := stop
      let site := scopes.at? i
      -- A row can supply a selector to a later indexed read.
      let grouped := if !call && text.contains '(' && (f.statements || Vive.Text.hasPair text ':') then
        (Frame.FamilyBody.group f.body i true).2 else text
      let column := text.contains '[' && site.any (!·.loops.isEmpty)
      let targets := separators grouped
      let qualifiers := (targets.map Prod.fst).eraseDups
      let computed := !qualifiers.isEmpty || f.statements && (grouped.contains '{' || supplied.get && spacedMember grouped || grouped.contains '`' &&
        Vive.Text.hasPair grouped ':' && joinedCatalog grouped) && (price grouped || guarded && column)
      let indexed := computed || hasSelector text || column
      let scope := shadows?.elim scope fun shadow => scope.map (shadow i)
      let loops := site.elim [] (·.loops)
      let selected := bodyTypes && readsType issued grouped && b.hasTypes.get
      let active? := if !selected || loops.isEmpty && issued.get.isEmpty then none else if loops.isEmpty && shadows?.isNone then some (scope,issued.get,none)
        else if shadows?.isSome then visible scope (scopes.sites[i]?.getD 0) else active.get[scopes.sites[i]!]?.bind Thunk.get
      let used := if properties.isEmpty || call then {} else
        mentions properties {} grouped
      unless indexed || selected || !used.isEmpty do continue
      let body := f.statements || site.any (·.body?.isSome) || Source.Bodies.logicalHead text.toSubstring.trimLeft
      let physical? := if selected && (!body || grouped.contains ':') then physicalLayout? issued grouped else none
      unless body || physical?.isSome do continue
      let grouped := physical?.getD grouped
      unless scopes.sites[i]?.all (fun k => margins[k]!.isSome) do continue
      valueReads := valueReads.insertMany used.toList
      -- An ordinary branch can end a place's lifetime inside a
      -- static scope. Reuse a read only with the same visible places.
      if stable || !f.statements && site.any (·.body?.isSome) && shadows?.isNone && scopes.words.isEmpty then
        let group := scopes.sites[i]?.getD 0
        let same? := if computed && !selected && !call then site.bind (·.sameArm?) else none
        let key := (same?.getD group,grouped)
        let (prior?,terms) := seen.getThenInsertIfNew? key i
        seen := terms
        if let some j := prior? then
          if places.get[i]!.introduced == places.get[j]!.introduced then continue
          seen := seen.insert key i
      let view := b.withSiblings scope fun name =>
        (scopes.earlier? i name).any (·.catalog) || (decls?.bind (·.localCodes?)).any (fun issued => issued i name)
      let tableSibling := fun root name =>
        localRoot scope.get root && (decls?.bind (·.localTables?)).any (fun issued => issued i name)
      let shadow := fun (root name : String) =>
        if f.statements then fragmentPlace f places i root else
        let names := places.get[i]!.names
        names.contains root || names.contains (leadingName name)
      let issuedFields := fun root name key col =>
        if !localRoot scope.get root then [] else
        scopes.issuedFields i (fun k => margins[k]?.all (·.isSome)) name key col
      let view := {view with place := shadow,tableSibling,issuedFields}
      let view := view.withIntervals f (.pure scopes) i loops
      let spelling := if selected then reviewPieces f scopes i grouped else grouped
      let assembled := selected && spelling.contains '{'
      -- A list forwarded from another column binds its quoted cells
      -- at the receiving loop. Keep that spelling and supplier.
      let typeRow := selected && f.statements &&
        (computed || guarded || assembled &&
          (!loops.isEmpty || !scopes.words.isEmpty || view.callPath?.any (!·.steps.isEmpty)))
      let read? := if computed || typeRow then issuedBody? view scopes i loops computed (typeRow || computed && labelled.get) scope bodies stable qualifiers else none
      let statement? := read?.map Prod.fst
      if let some (_,after) := read? then bodies := after
      -- A loop can clear inputs. With none supplied, only a marker
      -- left after row substitution can open a body selection.
      let captures := Core.deferredIndex fun _ => sites.get.bindings b i issuers
      let restore := fun (args : Captured) =>
        if loops.isEmpty || owners.get.2.isEmpty || captures.get.words.isEmpty then args else
        captures.get.restore args
      let mask := Core.deferredIndex fun _ => reached? (.pure sites.get.rows) i loops
      let project := fun (loops : List Frame.Family) =>
        if loops.isEmpty || owners.get.2.isEmpty || captures.get.words.isEmpty then loops else
        let projected := captures.get.project loops
        if !guarded then projected else
        -- Assign each supplier at its written position before dropping
        -- the rows that the invocation's guard excludes.
        match projected, mask.get with
        | col :: rest, some mask =>
          if col.rows.size != mask.size then projected else
          let rows := (col.rows.zip mask).filterMap fun (row,keep) => if keep then some row else none
          {col with rows} :: rest
        | _, _ => projected
      let shown := fun name => Frame.Substitution.text name captures.get.labels
      let names? := statement?.elim (some ({} : TypeOperands)) fun (_,_,names,_) => names
      if let some names := names? then
        let (args,typed,columns?) := active?.getD (scope,{},none)
        let mut typed := typed
        -- An earlier static name can offer exactly the labels of its
        -- catalog, including when the caller supplies the ordinal.
        if selected && !scopes.words.isEmpty then
          let earlier := (scopes.inputColumns f i []).reverse.filterMap fun j =>
            ((scopes.words.getD scopes.sites[j]! []).find? (·.1 == j)).map fun (_,k,_) => (j,k)
          unless earlier.isEmpty do
            let depth := fun j => (scopes.at? j).elim 0 (·.loops.length)
            let view := {view with supplied := links.get}
            let (_,columns,tags,openNames,_) := operandWords f view depth (privateWords f) (fun _ _ rows => rows) earlier none (restore scope.get) (project loops)
            if !tags.isEmpty && !loops.isEmpty && !owners.get.2.isEmpty then
              issuers := captures.get.issuers
              reads := shownPrices shown tags ++ reads
            else reads := tags ++ reads
            for c in columns.reverse do
              let #[key] := c.names | continue
              unless earlier.any (fun (_,k) => k == Frame.Family.unbraced key) do continue
              let values : List Fixed := c.rows.toList.map fun cells =>
                {site := f.definitionId,text := cells[0]!,literal := true}
              typed := typed.insert key values
            -- A syntax input can supply its own catalog. Even if the
            -- default selects a known label, another file can choose any.
            for k in openNames do
              let label : Fixed := {site := f.definitionId,text := marker k,literal := true,openWord := true}
              typed := (typed.erase (marker k)).insert k [label]
        if assembled || typeRow && guarded then
          let bindings := owners.get.1.get
          let view := if bindings.isEmpty then view else {view with supplied := bindings}
          typed := completedTypes f view inputs scope loops spelling typed names columns?
        unless typed.isEmpty do
          for name in layoutTypes view f loops args spelling {} (issued := typed) (row? := some i) do
            let allowed? := layoutFilter? args loops name
            -- A local prefix can select an emitted sibling. A whole
            -- supplied name still binds at its own definition.
            let local? := if name.key.front != '{' && name.key.contains '{' then
                decls?.bind (·.localTypes?) else none
            for a in typeWords f.definitionId typed name.key columns? do
              for ref in offeredTypes view typed a do
                let label := ref.selector?.getD a.text
                if a.site.1 == f.file && local?.any (fun issued => issued i name.key || issued i label) then continue
                if allowed?.all (fun test => test label) then reached := (a.site.1,label,ref) :: reached
      unless indexed do continue
      if f.statements && nextPrice ≤ i && hasColumnMember (!loops.isEmpty) grouped then
        let (stop,members) := directPrices view f scopes i loops stable
        nextPrice := stop
        reads := members ++ reads
      if computed then
        if let some (values,fields,_,complete) := statement? then
          reads := values ++ reads
          columnTypes := fields ++ columnTypes
          if complete then
            if view.callPath?.any (·.closed) && Frame.FamilyDirective.control? text.toSubstring.trimLeft == some "let" then
              originals := originals.insert i
            continue
      -- A replaceable collection need not have any concrete rows.
      -- Retain the catalog preceding an open input at its own site.
      let mut punctuation : Keys := {}
      for (key,target) in targets do
        if view.callPath?.any (·.supplied key) then
          if statement?.isNone then
            let (values,fields) := selectAt false f.definitionId (.offer true) view scope target
            reads := values ++ reads
            columnTypes := fields ++ columnTypes
        else if (argument? scope.get key).any (·.text == "::") then
          punctuation := punctuation.insert key "::"
      let (text,grouped) := if punctuation.isEmpty then (text,grouped) else
        let row := Frame.Substitution.scan grouped punctuation 0 0 ⟨f.file,{number := f.firstLine+i}⟩
        (row.text,row.text)
      -- A repeated column still names one cell while an optional
      -- argument leaves part of this issued selection open.
      let joint := statement?.isSome && computed && !loops.isEmpty && view.callPath?.any (·.selected)
      let select := selectAt joint f.definitionId
      -- Only an inner interval needs the guard from its enclosing
      -- literal row. An inner list can hide a different spelling.
      let mixed := computed && loops.head?.any (·.rows.isEmpty) && loops.tail.any (!·.rows.isEmpty)
      let read := fun (loops : List Frame.Family) (text : String) (selected : Bool) (exact : Array String) =>
        let origins := Core.deferredIndex fun _ =>
          sites.get.origins i text exact
        let choose := fun args (word : String) =>
          if selected || mixed && text != word && !word.contains '{' then
            let fromColumn := text.front == '{' || loops.any (·.names.contains (leadingName text))
            let homes := if fromColumn then origins.get.read word else []
            let homes := if homes.isEmpty then [f.definitionId] else homes
            homes.map fun home =>
              let source? := if home.1 == f.file then none else some (home,text)
              (source?,selectAt false home .input view args word)
          else
          if supplied.get || word.contains '{' || view.hasStaticInput || spacedMember word then
            let (reads,fields) := select (.body supplied.get) view args word
            let forwarded := if !call && supplied.get && word.contains '.' then
              forwardedMembers view f.definitionId args word else []
            [(none,(forwarded ++ reads,fields))] else []
        if loops.isEmpty then choose scope text else
          let loops := project loops
          let slots? := statementRows f scope.get loops
          let (paths,_,earlier) := matchingColumns f scope.get links inputs loops
            (.mk fun _ => operandGroups text true) (·.map (·.toList.map Frame.Family.roleKey)) none
          paths.toList.flatMap fun pairs =>
            let bound? := pairedSlots loops slots? pairs earlier
            let text := if view.interval?.isSome then reviewPieces f scopes i text else text
            let arm? := if mixed then scopes.arm? (scopes.sites[i]?.getD 0) else none
            let (args,terms) := if let some (g,yes) := arm? then
              -- A fixed column and its guard must use the same row,
              -- even when an inner interval has no enumerated cells.
              let emit := fun (words : List String) =>
                let tokens := Frame.rowTemplate (codeTokens f.definitionId words[1]!)
                let (env,check) := guardChoice f.file scopes.groups[g.parent]! (placeholders f).get tokens
                if check env == some (!yes) then none else some words.head!
              let values := [text,reviewPieces f scopes i g.selector]
              let (args,rows) := selectedRows scope.get loops bound? none values emit b.supplied
              (args,rows.filterMap id)
            else selectedRows scope.get loops bound? none [text] String.join b.supplied
            let args := restore args
            terms.toList.flatMap (choose (.pure args))
      let statement := f.statements && outer?.isNone
      let scalar := fun (key : String) => statement && key.front == '{' && (input? inputs.get key).isSome
      let groups : List TemplateDeclarations.Scope := if loops.isEmpty then [] else
        loopScopes scopes (scopes.sites[i]?.getD 0)
      -- At the entry, a replaceable list default can issue a literal
      -- cell. In a helper, retain the individual suppliers of the list.
      let suppliedList := fun (g : TemplateDeclarations.Scope) =>
        g.aliases?.isSome || b.supplied.isEmpty && g.literalList && g.loops.head?.any (·.argument?.isSome)
      let issued := issuedColumn (fun g k => suppliedList g || scalar k) groups
      let rows := if let some group := site.filter (fun g =>
          (text.contains '{' || statement) && (mixed || g.selected?.isSome || groups.any suppliedList ||
            loops.any (fun (l : Frame.Family) => l.names.any scalar))) then
        -- Keep the bracket on an indexed selector. Its offset and
        -- neighboring prices each use their own column assignment.
        let catalog := Vive.Text.hasPair text ':'
        let indexed := text.contains '['
        let values := if catalog then [] else read (group.forTerm text) text false #[]
        let operands := if !catalog && !indexed then [] else operandGroups text true (spelled := true) (indexed := indexed)
        let required := Core.deferredIndex fun _ =>
          marked.get.getD (scopes.sites[i]?.getD 0) #[] ++ holeNames text
        values ++ operands.flatMap fun (parts : Array String) =>
          if !parts.contains "::" && parts.back? != some "[]" then [] else
          let term := String.join parts.toList
          let bare? := if statement then bareColumn? group required term else none
          let holes := holeNames term
          let choices := bare?.elim [#[]] fun key => [#[],#[key]]
          choices.flatMap fun exact =>
            let rows? := group.matching? holes (exact := exact)
            let root := leadingName term
            let direct := statement && root.front != '{' && loops.any (·.names.contains root) &&
              issued root
            let selected := rows?.isSome || direct || holes.any issued
            read (rows?.getD (group.scalarRowsFor holes)) term selected exact
      else read loops grouped false #[]
      let named := !loops.isEmpty && !owners.get.2.isEmpty
      if named then issuers := captures.get.issuers
      for (source?,values,fields) in rows do
        let (values,fields) := if !named || captures.get.labels.isEmpty then (values,fields) else
          (shownPrices shown values,fields.map fun (r : IndexedRead) => {r with name := shown r.name})
        if outer?.isNone then
          if let some (home,term) := source? then
            let root := if term.contains '{' then term else marker (leadingName term)
            let (index,shown) := priceName providers f.definitionId home root
            providers := index
            reads := shownPrices shown values ++ reads
            columnTypes := fields.map (fun (r : IndexedRead) => {r with name := shown r.name}) ++ columnTypes
            continue
          else reads := values ++ reads
        columnTypes := fields ++ columnTypes
  let catalog := decls?.elim {} fun r =>
    let sites := Core.deferredIndex fun _ =>
      columnSources f.definitionId r.scopes scope.get owners.get.1 owners.get.2
    let origins := fun i text => sites.get.origins i text
    let receivers := fun i word => sites.get.receivers i word
    declarationCodes f body scope outer? r originals origins receivers fun view loops word =>
      expressionReads f view scope.get links inputs loops true word (static_ := true)
  reads := reads ++ catalog.direct
  let values := valueReads.toList.flatMap fun k => b.supplied[k]!.layouts
  let mut layouts := [values ++ available.layouts]
  if let some plan := b.plan? then
    if !plan.reads.isEmpty then
      let selectors := scopedSelectors f b scope.get (placeholders f) outer?
      for (site,text) in plan.reads do
        let group := decls?.bind (·.scopes.at? site) <|> selectors.get.at? site
        let local_ := shadows?.elim scope.get fun shadow => shadow site scope.get
        let seen := expressionReads f body local_ links inputs (group.elim [] (·.loops)) true (readTerms text)
        reads := seen.direct ++ reads
        layouts := seen.layouts :: layouts
  -- Reuse the resolved bindings. A default sees only earlier inputs.
  let mut earlier := enclosing
  -- A static word supplies text. Its selected catalog is resolved at
  -- the default, unlike a literal cell that carries its issuing site.
  if let some path := b.callPath? then
    for (key,_) in path.defaultWords do
      if let some label := (input? enclosing key).join then
        if label.site.1 != f.file then
          earlier := earlier.insert key (some {label with site := f.definitionId,spelling? := none})
  let mut next := 0
  let mut slots : Keys := {}
  let mut indexed := false
  let mut memberInput := false
  for i in [:f.parameters.size] do
    let p := f.parameters[i]!
    if let .capture (.value (some ty)) := p.input then
      unless literalName f ty.val do reads := types ty.val ++ reads
    let some text := p.default? | continue
    if !usesDefault i || text.toNat?.isSome || literalName f text then continue
    -- A skipped expansion must still resolve its callee and signature.
    if b.initializerChoices?.any (·.get.inactive) then continue
    for j in [next:i] do
      let param := f.parameters[j]!
      let value := passed[param.key]?.getD (if param.default?.isNone then none else scope.get[param.key]!)
      indexed := indexed || value.any Fixed.indexed
      memberInput := memberInput || value.any Fixed.memberInput
      earlier := earlier.insert param.key value
      if param.input matches .capture .constant then slots := slots.insert param.key param.key
    next := i
    let resolved? := if enclosing.isEmpty || !text.contains '{' then none else guardedDefaults? b earlier text
    if resolved?.any (·.inactive) then continue
    let inputs := Thunk.pure earlier
    if nameApplication inputs.get.contains text then
      reads := emittedNames f {b with supplied := links.get} inputs text ++ reads
    let view := resolved?.elim b fun issued => {b with initializerChoices? := some (.pure issued),priced := false}
    -- Unbound protected words can come from a private caller's
    -- computed names, even when this entry has no such parameter.
    let ambient := Thunk.mk fun _ => (holeNames text).filter fun slot =>
      (input? inputs.get (marker slot)).isNone && !b.pending.contains (marker slot) &&
        !b.callPath?.any (fun path => path.root.parameters.any fun q =>
          Frame.Family.roleKey q.key == Frame.Family.roleKey slot)
    let issued? := initializerReads? view f.definitionId ambient text
    if let some (values,fields) := issued? then
      reads := values ++ reads
      columnTypes := fields ++ columnTypes
    -- A protected local word can supply a catalog across calls. A
    -- literal column already has the live rows of its issued initializer.
    let inherited := !enclosing.isEmpty && b.callPath?.any fun path =>
      !path.defaultWords.isEmpty && (holeNames text).any fun k =>
        (path.defaultWords.lookup (marker k)).isSome && (input? enclosing (marker k)).isSome
    if resolved?.isNone && (inherited || issued?.isNone || b.callPath?.any openSyntax || b.computedPrefix f.definitionId inputs text) then
      let operands := if issued?.isSome || !text.contains '{' then inputs else inputs.map fun known =>
        ambient.get.foldl (init := known) fun env k =>
          let text := marker k
          env.insert text (some {site := f.definitionId,text})
      let text := issuedPieces text (fun k => earlier.contains k && b.quotedInput k) (fun _ => false)
      reads := operandReads b f.definitionId (lexicalInputs f [] operands).1 text ++ reads
      -- A syntax member can supply the dot and the stored field together.
      let suffix := memberInput && spacedMember text true
      if suffix || indexed || (text.contains '[' && hasSelector text) ||
          ((text.contains '.' || text.contains '{') && Vive.Text.hasPair text ':') || spacedMember text then
        let (amounts,fields) := selectAt false f.definitionId .input b operands text
        if suffix then reads := amounts ++ reads
        columnTypes := fields ++ columnTypes
    let contexts := if !f.statements && text.contains '.' && b.hasTypes.get then workers.get.getD p.key [] else []
    if contexts.isEmpty then
      let prior := issued.map fun values => values.filter fun k _ => inputs.get.contains k
      layouts := layoutTypes b f [] inputs text {} (initializer := true) (slots := slots) (prior := prior) :: layouts
    else
      -- Review a default once per worker and visible set of receiver
      -- types. Adding an unrelated local must leave the promise alone.
      let owners := Core.deferredIndex fun _ =>
        let ts := Frame.rowTemplate (codeTokens f.definitionId text)
        let names := ts.map fun t => (layoutField b f.definitionId inputs t).text
        (Std.HashSet.ofList names.toList).toList
      let mut seen : Std.HashSet (Option Nat × List (String × List String)) := {}
      let mut selected : Std.HashSet (Option Nat × List TypeSelection) := {}
      for h in contexts do
        let local_ := if h.names.isEmpty then [] else
          owners.get.filterMap fun k => (h.names.get? k).map (k,·)
        let key := (h.worker?.map (·.site),local_)
        if seen.contains key then continue
        seen := seen.insert key
        let refs := layoutTypes {b with layout := h} f [] inputs text {}
        unless selected.contains (key.1,refs) do
          selected := selected.insert (key.1,refs)
          layouts := refs :: layouts
  let explicit := layouts.reverse.flatten ++ catalog.layouts
  -- Coalesce another use of the same binding. Distinct imports can
  -- select a declaration already named by another operand or default.
  let newTypes := reached.reverse.eraseDups.filterMap fun (_,name,ref) =>
    if explicit.contains ref && b.display ref.key == name then none else some ref
  return ({catalog with direct := reads,columnTypes,layouts := newTypes ++ explicit},bodies)

private def groupedOperand (text : String) :=
  text.front == '(' && text.back == ')' || text.front == '[' && text.back == ']'

/-- An assembly loop can select a bracketed list's members. A
    parenthesized list or a marker can supply a whole call's operands. -/
private def suppliedList? (link : Link) :=
  link.tuple?.filter fun (_,text) => text.front == '(' || text == ".."

private def suppliedTuple (p : Operand) :=
  !p.input.captured && !omitted p && (groupedOperand p.text || p.text == ".")

/-- Bind lists and arithmetic defaults in parameter order. -/
private def defaultOperands (b : Review) (f : Frame.DeclarationFamily) (passed known : Captured)
    (links : Thunk Links) (selected? : Option Captured := none) : StateM Reads (Thunk Links) := do
  let default? := fun (p : Frame.TemplateFormal) =>
    p.default?.filter fun text => !p.input.captured &&
      (text == "." || text == ".." || groupedOperand text || (rangeKey? known text).isSome) && !passed.contains p.key
  let priced := links.map fun args => args.values.any (·.amount?.isSome)
  let derived := fun (p : Frame.TemplateFormal) =>
    !p.input.captured && !passed.contains p.key && p.default?.any fun text =>
      text.contains ':' || priced.get && !Identifier.valid text
  unless f.parameters.any (fun p => derived p || (default? p).isSome) do return links
  let mut earlier : Captured := {}
  let mut names : Links := {}
  for p in f.parameters, i in [:f.parameters.size] do
    let mut link := links.get[p.key]!
    if let some text := default? p then
      let family := {f with parameters := f.parameters.extract 0 i,locals := {}}
      let route := Thunk.pure names
      let inputs := Thunk.mk fun _ => syntaxKeys family
      let local_ := selected?.elim earlier fun args => earlier.map fun key _ => args[key]!
      let owner : OperandScope := ⟨family,0,earlier,route,local_,route,inputs,[],[],f.statements,.pure {},true⟩
      let part? := rangeKey? earlier text
      let prior? := (part?.bind (input? names)).bind Link.tuple?
      let home := prior?.elim (← get).tuples.size Prod.fst
      link := {link with tuple? := some (home,if part?.isSome then ".." else text)}
      if prior?.isNone then modify fun r => {r with tuples := r.tuples.push owner}
    else if !p.input.captured && !passed.contains p.key then
      if let some ref := (p.default?.bind (input? names)).bind (·.tuple?) then
        link := {link with tuple? := some ref}
    if !p.input.captured && !passed.contains p.key && !link.argument then
      if let some text := p.default? then
        let child := fun key => (input? names key).bind Link.amountTerm?
        let parts? := child text <|> do
          guard (text.contains ':' || !Identifier.valid text && names.values.any (·.amount?.isSome))
          let a ← known[p.key]!
          issueAmount? b earlier {a with site := f.definitionId} link text true names
        link := {link with amount? := parts? <|> link.amount?}
    earlier := earlier.insert p.key known[p.key]!
    names := names.insert p.key link
  return .pure names

/-- An explicit operand hides the helper's parameter name. A range
    supplying a required operand uses the name as a caller lookup. -/
private def callInputs (b : Review) (home site : Origin) (available : Links) (args : List Operand) (supply : String → Option Observed → Option Fixed)
    (read : Bool → String → Bool × Observed × List String) (queries : Operand → String → Links → List TypeSelection)
    (spelled : Operand → Option Spelling := fun _ => none) (tuple? : Option Nat := none)
    (privateSlots : Keys := {}) (roles : Operand → Option RoleSource := fun _ => none)
    (marker? : Option OperandScope := none) (sources : Std.HashMap String RowOperand := {})
    (types : Std.HashMap String TypeOperand := {}) (offers := false) :
    Captured × Links × List Actual :=
  -- A caller can pass a projection or a parenthesized expression.
  let parameters := Thunk.mk fun _ => publicLinks available
  let supplied := Thunk.mk fun _ => linkBindings available
  let expressions := Thunk.mk fun _ => layoutLinks available
  let carried := Thunk.mk fun _ => propertyInputs expressions.get
  args.foldl (init := ({},{},[])) fun (syntax_,next,actuals) p =>
    let issued? := if types.isEmpty then none else types[p.key]?
    let source? : Option RowOperand := if sources.isEmpty then none else sources[p.key]?
    let source? := source? <|> match issued? with
      | some (.word a) =>
        some (.supplied ⟨p.supplied?.isSome,some a,{text := a.text,static? := some a.site,kind := .caller}⟩)
      | _ => none
    if let some (.supplied first) := source? then
      (syntax_.insert p.key first.syntax?,next.insert p.key first.operand,first :: actuals)
    else
    let owner? := if p.supplied?.isSome then marker? else none
    let values := if omitted p then next else owner?.elim available (·.links.get)
    let text := operandText p
    let alias? := input? values text
    let (direct,observed,members) := if !(p.input.captured && (source? matches some (.capture ..))) &&
        alias?.isNone && !omitted p &&
        (offers || selectsCode text || nameApplication values.contains text) then
      read p.input.captured text else (false,[],[])
    let link := alias?.getD <|
      if Identifier.valid text || text.toNat?.isSome then {text} else
      let keys := if omitted p then linkBindings next else supplied.get
      let raw := substitute text keys
      let reads := constants observed
      let argument := !omitted p && !(mentions parameters.get {} text).isEmpty
      -- Resolve a supplied expression at its original type sites. Later
      -- helpers may forward it verbatim or embed it in another expression.
      let layouts := if omitted p then [] else
        queries p (if argument && composed text then raw else text) expressions.get
      let tuple? := tuple?.bind fun i => if suppliedTuple p then some (i,text) else none
      let prior := if layouts.isEmpty || carried.get.isEmpty then [] else
        (mentions carried.get {} text).toList.map fun k => expressions.get[k]!
      let expression? := if prior.isEmpty then none else some (prior.flatMap fun a => a.expression?.getD [])
      let layouts := if issued?.isNone || prior.isEmpty then layouts else
        (layouts ++ prior.flatMap (·.layouts)).eraseDups
      {text := raw,reads,members,layouts,expression?,tuple?,kind := if argument then .caller else .fixed}
    -- A typed argument is read at entry. Only syntax can defer the
    -- same expression until the callee uses its value.
    let expression? := if p.input.captured then none else match issued? with
      | some (.value _ literal) => some (literal ++ link.expression?.getD [])
      | _ => link.expression?
    let follows? := if omitted p && !p.input.captured then alias?.map (·.copied text) else none
    let interpolation :=
      if link.interpolation != .pending || p.input.captured || !text.contains '{' then link.interpolation
      else if omitted p then .defaulted
      else if alias?.isSome && Frame.Family.bracedName text && !values.contains text then .supplied
      else .pending
    -- The receiving slot also owns a label selected by a closed operand.
    let captured := link.argument || !link.members.isEmpty
    let static? := if captured && (p.input matches .capture .constant) then some site else
      link.static? <|> if text.front != '{' then none else
        (input? values (leadingName text)).bind Link.static?
    let link := {link with follows?,applied := follows?.isSome,interpolation,static?,expression?}
    let link := match source? with
      | some (.column k) => {link with column? := some k}
      | some (.capture source reads) =>
        -- The issued prices belong to the written expression, even
        -- when symbolic alternatives give it different spellings.
        {link with reads,text := if p.input matches .capture (.value _) then source else link.text}
      | _ => link
    let given := !omitted p && !p.input.captured
    let values? := if direct && !p.text.isEmpty then some observed else none
    -- A default marker may be overridden by a single operand. Its
    -- default spelling is meaningful only as a range.
    let value := if !given || link.tuple?.any (·.2 == "..") then none
      else if let some owner := owner? then argument? owner.local_ text
      else (supply p.text values?).map fun a =>
        let a := match issued? with
          | some (.name refs) => {a with refs? := some refs}
          | _ => a
        -- The public operand can use the same input in several slots.
        let a := if link.argument && composed a.text && a.text == p.text then
          {a with text := link.text} else a
        let a := privateSlots[p.key]?.elim a fun k => {a with privateColumn? := some k}
        let a := (spelled p).elim a fun hint => {a with spelling? := some hint}
        (roles p).elim a fun choice => {a with workerRole? := some choice}
    let link := if !given || alias?.isSome ||
        !(text.contains ':' || !Identifier.valid text && text.toNat?.isNone &&
          values.values.any (·.amount?.isSome)) then link else
      let parts? := value.bind fun a =>
        issueAmount? b {} {a with site := home} link text false values observed
      {link with amount? := parts?}
    -- A supplied static amount also replaces the helper's default.
    -- Keep a caller's choice open even when it supplies no fixed value.
    let syntax_ := if given then syntax_.insert p.key value
      else if !omitted p && p.input matches .capture .constant then
        let value? := if link.argument then none else (supply text values?).map fun a =>
          if let [name] := link.members then {a with text := name,literal := true,refs? := none} else
          (integerDigits? a.text).elim a fun digits => {a with text := digits}
        syntax_.insert p.key value?
      else syntax_
    (syntax_,next.insert p.key link,⟨p.supplied?.isSome,value,link⟩ :: actuals)

/-- Project the typed operand at its original site. An open syntax
    assignment can select a private column or relay its name. -/
private def capturedPrices (b : Review) (path? : Option CallPath) (target : NestedUse) (grouped : Bool)
    (carried : Std.HashMap String RowOperand) : StateM Reads (Std.HashMap String RowOperand) := do
  let some path := path? | return carried
  unless path.selected do return carried
  let args := target.operands.filter fun p =>
    (p.input.captured || path.closed && path.multiple) &&
      !omitted p && selectsCode (operandText p) true
  if args.isEmpty then return carried
  let fixed := path.fixedSyntax
  if !fixed && grouped then return carried
  -- The issuing path is independent of the lexical substitutes
  -- a parent offers for an open syntax column.
  let key? := if fixed || !path.root.statements || !b.pending.isEmpty then none else
    some (BodySite.ofPath b.subject path,args.map fun p => (p.key,operandText p))
  if let some key := key? then
    if let some values := (← get).captures[key]? then return carried.insertMany values
  let some call := path.call?.get | return carried
  let issued := call.inputCall
  let ambient := Thunk.mk fun _ => path.ambient? issued.headers
  let assigned? : Option (Array (Invocation × CallPath)) := if fixed then some #[] else do
    guard (issued.headers.any insertedList)
    let node ← (path.marked?.getD path.call?).get
    let complete := fun (item : Invocation × CallPath) =>
      singleSyntax item.2 && hasListColumns path.root issued.headers item.1.inputCall.headers
    if complete (node,path) then return #[(node,path)]
    -- Bind a supplied iteration keyword before identifying its cells.
    let original := path.initial
    let offered := node.inputCall
    let controls ← iterationCalls? path original node offered.headers (args.toArray.filterMap (offered.inputRow? ·.key))
    guard (controls.exact && controls.nodes.all complete)
    return controls.nodes
  let some assigned := assigned? | return carried
  let file := path.root.file
  let books := b.issuedBooks file
  let read := fun (key : String) (c : IssuedCall) (slots : List String) (owner : Option Invocation) => do
    let site ← c.site?
    let row ← match c.use.values.find? (·.formal == key) with
      | some v => some (Frame.FamilyFragment.captured site (Frame.FamilyFragment.captureInputs c.use) v)
      | none => c.inputRow? key
    let rows := c.headers.push row
    let rows := if owner.any (!·.openValues.isEmpty) then exposeInitializer rows c.headers.size else rows
    let guarded? := if path.closed then none else statementControl? path.root rows
    let (sites,ts,_,_) ← (issuedSpelling file rows c.headers.size true (some books) owner (guarded? := guarded?)).toOption
    let ts := ts.filter (·.line > c.headers.size)
    if !ts.any (·.text != "<eof>") then return ([],false)
    let actual := ts.map fun t => ambientToken slots t.operandName
    let actual := if fixed then actual else Frame.rowTemplate actual
    let (reads,_) := openSelections {b with callPath := .pure path?} target.family.definitionId
      {} (.pure {}) actual (.initializer sites #[]) (joint := !fixed)
    let independent := owner.any fun node => independentNames node actual
    guard (independent || !reads.isEmpty)
    return (constants reads,independent)
  let calls := assigned.flatMap fun (node,choice) =>
    choice.listCalls node (issued.headers.filter insertedList)
  let mut prices := []
  for p in args do
    let ordinary := read p.key issued [] none <|> ambient.get.bind fun (c,slots) => read p.key c slots none
    let project := fun (node : Invocation) => read p.key node.inputCall [] (some node)
    let observed := ordinary.toList ++ calls.toList.filterMap project
    if observed.isEmpty || observed.any Prod.snd then continue
    let reads := (observed.flatMap Prod.fst).eraseDups
    prices := (p.key,RowOperand.capture (operandText p) reads) :: prices
  if let some key := key? then
    modify fun r => {r with captures := r.captures.insert key prices}
  return carried.insertMany prices

/-- The caller's private column can name one slot of a tuple while
    supplying the value of the input that names another. -/
private def rowOperands (known : Captured) (links : Thunk Links)
    (loops : List Frame.Family) (args : List Operand) (nested : Bool)
    (groups : Thunk (List TemplateDeclarations.Scope)) : Std.HashMap String RowOperand := Id.run do
  let tuple := loops.any (·.names.size > 1)
  if !nested && !tuple then return {}
  let unbound := nested && loops.any (·.rows.isEmpty)
  let role := Frame.Family.roleKey
  let mut sources := {}
  for p in args do
    if omitted p || p.input.captured then continue
    let n := operandText p
    -- A replaceable list can have no rows at review time. Resolve
    -- the column by the same exact or protected role as a supplied row.
    if unbound then
      let g? := groups.get.find? fun g =>
        g.loops.head?.any fun l => (columnIndex? n l g.loops.tail).isSome
      if g?.any (fun g => g.loops.head?.any (·.rows.isEmpty) &&
          (input? links.get g.dependency).any (·.argument)) then
        sources := sources.insert p.key (.supplied ⟨false,none,{text := n,kind := .caller}⟩)
        continue
    if nested && n.front != '{' && loops.any (·.names.contains n) then
      sources := sources.insert p.key (.column n)
    if !tuple then continue
    let some a := input? links.get n | continue
    let some k := a.column? | continue
    let root := role k
    if root != role n then continue
    -- In a row binding T and {`T`}, an unbound {T} reads the bare
    -- column. It cannot stand for the separately named protected slot.
    let input := if known.contains n then n else Frame.Family.unbraced n
    let uses := loops.any fun l => l.names.contains k && hasPeer l k root &&
      !l.names.contains n && !(known.contains input && l.names.contains input) &&
      !(n == marker root && l.names.contains ("{`" ++ root ++ "`}"))
    if uses then
      sources := sources.insert p.key (.supplied ⟨p.supplied?.isSome,argument? known n,a⟩)
  return sources

private def offeredSlot (p : Operand) :=
  let word := operandText p
  if word.front == '{' then leadingName word else word

/-- A plain hole can refer to a quoted input. Its supplied name
    can also bind a column when the caller offers a whole quote. -/
private def quotedInput? (inputs : Thunk Keys) (word : String) : Option String := do
  guard (word.front == '{')
  let key ← input? inputs.get word
  guard (Frame.Family.unbraced key != Frame.Family.unbraced word)
  return Frame.Family.roleKey key

private def ambientHeader (key value : String) :=
  "  static for " ++ key ++ " in [" ++ value ++ "]"

private def ambientCell (key : String) :=
  "`" ++ marker (Frame.Family.roleKey key) ++ "`"

/-- Each path gives the column names used by one requirement.
    Supply their public inputs together so the binder selects the cells. -/
private def jointInputs (f : Frame.DeclarationFamily) (keys : Keys)
    (requested : List String) (links : Thunk Links) (paths : Array ColumnPath) (loops : List Frame.Family) :
    Array ColumnOffer := Id.run do
  let mut found := #[]
  let mut seen : Std.HashSet (List String) := {}
  let root := fun column => do
    let a ← input? links.get column
    guard a.argument
    input? keys a.text
  let marked := requested.filter fun k => loops.any (·.names.contains k)
  let cols := loops.flatMap (·.names.toList)
  let binders := (cols.filterMap root).eraseDups
  if binders.tail.isEmpty then return #[]
  let copies := cols.filterMap fun k => if (input? links.get k).any (·.applied) then root k else none
  let groups := paths.map fun pairs =>
    pairs.filterMap fun m => (root m.column).map fun k => (k,m.operand)
  let holes := binders.flatMap fun k => marked.map fun n => [(k,n)]
  -- A column can receive the exact quote written for its input.
  let own := cols.filterMap fun column => do
    let k ← root column
    let quote := "`" ++ Frame.Family.roleKey column ++ "`"
    guard (requested.contains quote || requested.contains (marker quote))
    return (k,quote)
  let mut choices := (groups.push own).filter (!·.tail.isEmpty)
  -- An independent column can take a literal argument's name
  -- while its neighbors keep their protected caller values.
  unless own.isEmpty do
    for pairs in groups do
      if !pairs.isEmpty && pairs.all (fun p => !own.any (·.1 == p.1)) then
        choices := choices.push (pairs ++ own)
  -- An independent input can take an explicit column's name or
  -- repeat a name that a default also copied in this invocation.
  for pairs in groups ++ holes.toArray do
    if pairs.isEmpty then continue
    let shared := marked ++ pairs.filterMap fun (k,n) => if copies.contains k then some n else none
    if shared.isEmpty then continue
    for k in binders do
      unless pairs.any (·.1 == k) do
        for n in shared do choices := choices.push ((k,n) :: pairs)
  -- A bare column can take the name of a requested hole. If a
  -- column declares a slot, its wrapped spelling also matters.
  let wrapped := cols.any (·.front == '{')
  let args := f.parameters.toList
  for pairs in choices do
    let slots : Keys := .ofList pairs
    if slots.size < 2 then continue
    let tail := args.reverse.takeWhile fun q => !slots.contains q.key && Frame.DeclarationFamily.optional q
    let actuals := args.take (args.length-tail.length)
    let forms := actuals.foldr (init := #[[]]) fun p rows =>
      let key := slots.getD p.key p.key
      let plain := if slots.contains p.key then Frame.Family.unbraced key else key
      let names := rows.map (plain :: ·)
      if wrapped && plain != key then rows.map (key :: ·) ++ names else names
    for values in forms do
      let (known,names) := seen.containsThenInsert values
      seen := names
      if known then continue
      found := found.push (values,none,[])
      let mut scopes : List (String × Option String) := []
      for p in actuals, term in values do
        unless slots.contains p.key do continue
        let name := Frame.Family.unbraced term
        let slot := marker name
        unless requested.contains slot do continue
        -- A name and a separately supplied hole can share the caller's
        -- column. Its presence changes which copied cell wins.
        if term == slot && marked.contains slot && values.contains name then
          let header := ambientHeader name name
          found := found.push (values,some header,[])
        let cell := ambientCell p.key
        for h in (if term == name then [slot] else [name,slot]) do
          let header := ambientHeader h cell
          found := found.push (values,some header,[cell])
        unless scopes.any (·.1 == slot) do
          -- A marked input may bind a column by the supplied spelling.
          -- Give the column its own name and leave the other cells open.
          scopes := (slot,if term == slot then none else some cell) :: scopes
      -- Independent caller slots can supply several components of
      -- one private name. Preserve the remaining literal components.
      if !scopes.tail.isEmpty then
        let cells := scopes.map fun (slot,cell?) => cell?.getD (Frame.Family.unbraced slot)
        let tuple := fun fields => "(" ++ String.intercalate "," fields ++ ")"
        let header := ambientHeader (tuple (scopes.map Prod.fst)) (tuple cells)
        found := found.push (values,some header,scopes.filterMap Prod.snd)
  return found

/-- Replay spellings that can bind a private column. An earlier
    public name can also choose a later, omitted syntax default. -/
private def columnOffers (path : CallPath) (terms : List String)
    (links : Thunk Links) (paths : Array ColumnPath)
    (loops : List Frame.Family) (bound : String → Bool) (inputs : Thunk Keys) : Array ColumnOffer := Id.run do
  let formals := path.root.parameters.toList
  let syntax_ := formals.filter fun p => !p.input.captured
  let keys := Thunk.mk fun _ => syntax_.foldl (init := ({} : Keys)) fun m p =>
    let key := Frame.Family.roleKey p.key
    ((m.insert p.key p.key).insert key p.key).insert ("`" ++ key ++ "`") p.key
  let used := path.used
  let marked := loops.any fun l => l.names.any fun k => k.front == '{' || k.front == '`'
  let slots := terms.flatMap fun word =>
    let x := Frame.Family.roleKey word
    let q := "`" ++ x ++ "`"
    if bound x then [x,marker x,q,marker q] else
    -- A literal cell can give another column the spelling of its
    -- own binder. A caller can supply the hole of that binder.
    let aliases := loops.flatMap fun l => l.names.toList.zipIdx.flatMap fun (k,i) =>
      if !l.rows.any (fun row => Frame.Family.roleKey row[i]! == x) then [] else
      let name := Frame.Family.roleKey k
      [marker name,marker ("`" ++ name ++ "`")]
    -- A protected name can keep an earlier binding of the same hole.
    word :: x :: (if marked && word.front == '{' then q :: aliases else aliases)
  -- An enclosing quoted column can make a marked argument select
  -- an earlier protected cell when it carries a later column’s name.
  let mut headers := #[]
  if terms.any (fun word => !bound (Frame.Family.roleKey word)) then
    for (l,i) in loops.zipIdx do
      for k in l.names do
        if k.front != '{' then continue
        let cells := ((loops.take i).flatMap fun inner => inner.rows.toList.flatMap fun row =>
          row.toList.filter (fun name => Identifier.valid name)).eraseDups
        if cells.isEmpty then continue
        let quote := "`" ++ Frame.Family.roleKey k ++ "`"
        let header := ambientHeader quote (String.intercalate "," cells)
        headers := headers.push (marker quote,header)
  let literals := terms.eraseDups.filter fun word =>
    let name := Source.memberName word
    Identifier.valid name && !bound name
  let quoted := terms.filterMap (quotedInput? inputs)
  let literals := if quoted.isEmpty then literals else (quoted ++ literals).eraseDups
  let mut offers := #[]
  for p in syntax_ do
    if !used.contains p.key then continue
    let quote := "`" ++ Frame.Family.roleKey p.key ++ "`"
    let authored := path.root.body.any fun row => !(row.splitOn quote).tail.isEmpty
    let slots := if authored || !quoted.isEmpty then quote :: slots else slots
    let omitted := formals.reverse.takeWhile fun q => q.key != p.key && Frame.DeclarationFamily.optional q
    let actuals := formals.take (formals.length - omitted.length)
    let follows := omitted.any fun q =>
      used.contains q.key && q.default?.any (fun d => (mentions keys.get {} d).contains p.key)
    let slots := if !follows then slots else
      slots ++ loops.flatMap fun l => l.rows.toList.flatMap fun r =>
        r.toList.filter (fun cell => Identifier.valid cell)
    let args := fun term => actuals.map fun q => if p.key == q.key then term else q.key
    for term in slots.eraseDups do offers := offers.push (args term,none,[])
    for (role,header) in headers do offers := offers.push (args role,some header,[])
    -- A name carried by a caller's own column can select a different
    -- cell from that same name written directly at the call.
    if !literals.isEmpty then
      let key := marker (Frame.Family.roleKey p.key)
      let header := ambientHeader key (String.intercalate "," literals)
      offers := offers.push (args key,some header,[])
    -- If the caller’s cell survives both calls, leave that input
    -- open. A protected inner column can still supply a fixed name.
    let cell := ambientCell p.key
    for slot in terms do
      let quote := Frame.Family.unbraced slot
      if slot.front != '{' then continue
      for (h,arg) in [(slot,quote),(quote,slot),(slot,slot)] do
        let header := ambientHeader h cell
        offers := offers.push (args arg,some header,[cell])
  if !syntax_.tail.isEmpty then
    offers := offers ++ jointInputs path.root keys.get terms links paths loops
  return offers

/-- In a closed call a column can receive the spelling of a lexical
    operand. Read its actual cell after earlier headers have bound. -/
private def issuedOperands (path : CallPath) (b : Review) (templates : Thunk Source.FamilyMap)
    (f : Frame.DeclarationFamily) (target : NestedUse) (loops : List Frame.Family)
    (inputs : Thunk Keys) (scopes : Thunk Scopes) (links : Thunk Links) (paths : Array ColumnPath)
    (known : Captured) (carried : Std.HashMap String RowOperand) (inherited? : Option OperandRelay) (narrowed : Bool) :
    Option (Option OperandRelay × StateM Reads (Array (Std.HashMap String RowOperand) × Option Nat)) := do
  -- Each header sees the enclosing column. The call sees the last one.
  let subject := b.subject
  let open_ := !path.closed
  let bound := fun key => loops.any (fun l => l.names.any (fun k => Frame.Family.roleKey k == key))
  let step ← path.steps.head?
  let guarded := !open_ && step.columns.any fun i =>
    Frame.FamilyDirective.control? f.body[i]!.toSubstring.trimLeft == some "if"
  let headers := if open_ then [] else (step.line :: step.columns.reverse).filterMap fun i => do
    let scope ← scopes.get.at? i
    guard scope.literalList
    let row ← scope.loops.head?
    return (scope,row)
  let lists := headers.filter fun (scope,_) => guarded || scope.dependency.front != '['
  let given := target.operands.filter fun p => !omitted p && !p.input.captured
  -- A calculated name can consume a column with no bare reference
  -- to that column in the caller's operands.
  let computed := given.any (formula ∘ operandText)
  -- All columns of a closed tuple belong to one row, including a
  -- digit or quoted label supplied by an enclosing literal list.
  let paired := computed || !open_ && path.multiple && given.any (fun p => rowReads loops (operandText p))
  -- The original tuple already pairs the list with its neighbors.
  -- A guard needs the projection until we know which rows survive.
  if !open_ && paired && given.any (fun p => (operandText p).front == '[') then
    guard (guarded && !narrowed && variableConditions f scopes.get (some step.columns))
  let source? := fun name => inherited?.bind fun r => input? r.names name
  let relay := fun (p : Operand) =>
    let key := operandText p
    inherited?.isSome && ((source? key).isSome || key.contains ':' && composed key &&
      (holeNames key).any fun v => (source? (marker v)).isSome)
  -- An input and a column can use different roles of the same
  -- name. Reissue the caller's choices to find which cell wins.
  let peers := if !open_ then [] else f.parameters.toList.filterMap fun p =>
    let key := Frame.Family.roleKey p.key
    if p.input.captured || !bound key then none else
    let sees := fun k => loops.any (·.names.contains k)
    if sees p.key || sees key && !sees (marker key) ||
        given.any (fun a =>
          let n := operandText a
          composed n && (holeNames n).any (fun k => Frame.Family.roleKey k == key)) then some key else none
  let selected := computed || !peers.isEmpty || !lists.isEmpty || loops.any fun l =>
    paired && l.names.size > 1 || l.names.any (fun k => (input? inputs.get k).isSome)
  guard (selected || inherited?.isSome)
  let columns := if paired then headers else lists
  let component := fun (p : Operand) =>
    let word := operandText p
    let name := Source.memberName word
    paired && word.front == '`' && Identifier.valid name &&
      loops.any (fun l => l.names.contains name) &&
      !loops.any (fun l => l.names.contains word || l.names.contains (marker word))
  let lexicalName := fun (again : Bool) word =>
    let key := Frame.Family.roleKey word
    let name := if open_ then Frame.Family.unbraced else Frame.Family.roleKey
    let formal := name word
    Identifier.valid key && (again || peers.contains key || !f.parameters.any (fun x => name x.key == formal)) &&
      (if bound key then open_ else !f.locals.keys.contains key)
  let pieces := fun s => if composed s then (holeNames s).toList.map marker else [s]
  let lexical := fun p =>
    let word := operandText p
    lexicalName (relay p) (if open_ then offeredSlot p else word) &&
      (!open_ || !composed word || relay p || (pieces word).all (lexicalName false))
  let joined := fun word =>
    let names := pieces word
    names.any (bound ∘ Frame.Family.roleKey) && names.all (lexicalName false)
  let projections := given.filterMap fun p => do
    guard (relay p || selected && p.supplied?.isNone)
    let word := operandText p
    if let some (g,l) := columns.find? (fun (_,l) => rowReads [l] word) then
      if composed word then return (p,none)
      let key := Frame.Family.unbraced word
      let column? := l.names.findIdx? (· == word) <|> l.names.findIdx? (· == key)
      let quoted := column?.any fun i => l.rows.any fun row =>
        row[i]!.front == '`' && !suffixPart row[i]!
      if !quoted then return (p,none)
      if path.multiple then return (p,some g.site)
    guard (component p || lexical p ||
      open_ && composed word && joined word || paired &&
      (bound (Frame.Family.roleKey word) || suffixPart word || (Frame.primitiveCell? word).isSome || formula word))
    return (p,none)
  let words := projections.map Prod.fst
  -- Keep every consumed input on the same projected row. An unused
  -- input can stay symbolic even if its hole remains unresolved.
  guard (!words.isEmpty)
  -- Each inherited hole already projects its independent cell.
  -- Reissuing the same selectors adds no other readings.
  let requested := if !open_ then [] else (words.flatMap (pieces ∘ operandText)).eraseDups
  guard (!open_ || requested.any (·.startsWith "{`") || !(requested.all fun k => paths.any fun ms =>
    ms.any fun m => m.keepsHole && marker m.operand == k))
  let holes : List Operand := if !path.multiple || words.length == given.length then [] else
    let needed := words.foldl (init := target.readInputs) fun keys p => keys.erase p.key
    given.filter fun p =>
      let n := operandText p
      -- A separate public input can vary independently of this row.
      let independent := open_ && !bound (Frame.Family.roleKey n) && !rowReads loops n &&
        (input? links.get n).any (·.argument)
      needed.contains p.key && !independent
  guard (holes.all fun p => p.supplied?.isNone)
  let words := if holes.isEmpty then words else words ++ holes
  let projections := if holes.isEmpty then projections else projections ++ holes.map fun p => (p,none)
  -- A name supplied through a whole quote can select a different cell
  -- at an explicit hole in the receiver. Keep that role and its marks.
  -- A copied default may keep the whole spelling while its explicit
  -- hole selects a different cell. Read both at the receiver.
  let follows := fun (p : Operand) => lexical p && (open_ || relay p || (operandText p).contains '`')
  let formals := Thunk.mk fun _ => syntaxKeys target.family
  let projections := target.operands.foldl (init := projections) fun projections p =>
    if !omitted p || p.input.captured then projections else
    let source? := p.default?.bind (input? formals.get)
    match source?.bind (fun k => projections.find? (fun x => x.1.key == k)) with
    | some (src,_) =>
      if follows src then
        projections ++ [({src with key := p.key},none)]
      else projections
    | none => projections
  let projected := projections.map Prod.fst
  -- A helper can forward a whole operand whose receiver uses its hole.
  let forwards := Thunk.mk fun _ => target.family.body.any fun row =>
    Frame.FamilyDirective.invokes row.toSubstring
  let pins := projected.flatMap fun p =>
    let bare := [p]
    if !follows p || !Identifier.valid (Source.memberName p.key) then bare else
    let slot := marker p.key
    let hole := marker (Source.memberName p.key)
    let keys := ({} : Keys).insert p.key p.key |>.insert slot slot
    let keys := if hole != slot && input? (syntaxKeys target.family) hole == some p.key then
      keys.insert hole slot else keys
    let used := target.family.body.foldl (mentions keys) {}
    let used := target.family.parameters.foldl (init := used) fun acc q =>
      q.default?.elim acc (mentions keys acc)
    if !(used.contains slot || forwards.get && used.contains p.key) ||
        target.family.parameters.any (·.key == slot) then bare else
    -- A marker can forward the whole name even when no token
    -- names it. Keep the explicit hole alongside that operand.
    [p,{p with key := slot}]
  let explicit := pins.length != words.length
  let Seen := Std.HashSet (List IssuedCell)
  let read : Option Invocation → IssuedCall → List String → Seen → Option (IssuedSlots × Seen) := fun node? call symbols prior => do
    let site ← call.site?
    let u := call.use
    -- A forwarded guard needs the static word from this same row.
    let tested := computed && !path.closed &&
      u.family.parameters.any (fun p => p.input matches .capture .constant) &&
      u.family.body.any (fun row => Frame.FamilyDirective.control? row.toSubstring.trimLeft == some "if")
    let (site,params) ← if !explicit || tested then pure (site,u.family.parameters) else do
      let params := pins.toArray.map (·.toTemplateFormal)
      let row := "expand " ++ u.name ++ "(" ++ String.intercalate "," (pins.map (·.key)) ++ ")"
      let origin : Frame.RowOrigin :=
        {file := some u.family.file,number := u.family.firstLine,statement? := u.family.statement?,
         caller := u.bindings,privateRoots := u.privateRoots,fragment := Frame.LocalRow.authored? row u.keys}
      let site ← (Frame.expandLine u.family.file origin row 0 u.bindings call.pad).toOption
      pure (site,params)
    collect node? paired call site params projections holes lexical component (pins.length != projected.length) symbols prior
  let supply := fun (slots : List IssuedCell) =>
    slots.foldl (init := carried) fun values (k,value) =>
      let link : Link := value.elim {text := k,kind := .caller} fun a =>
        if !a.text.contains ':' || !a.text.contains '{' then {text := a.text} else
        let observed := selectableCodes b a.site {} false (.pure {}) a.text
        let link : Link := {text := a.text,reads := constants observed}
        let amount? := issueAmount? b {} a link a.text false {} observed
        {link with amount?}
      values.insert k (.supplied ⟨false,value,link⟩)
  let batch := fun (choices : IssuedSlots) =>
    -- A list or expression may stay with the caller in just one offer.
    -- Equal first uses identify a batch only when the same slots are
    -- supplied throughout. An open call carries its own row first.
    let first := (choices[0]?.any List.isEmpty).toNat
    let same := choices.size > first+1 && choices.all (fun xs =>
      xs.isEqv choices[first]! (fun a c => a.1 == c.1)) first
    (choices.map supply,if same then some first else none)
  let forward := fun (offers : Array ColumnOffer) =>
    if !forwards.get then none else
    let owners := (projected.filter follows).map fun p =>
      let word := operandText p
      let prior? := if bound (Frame.Family.roleKey word) then none else source? word
      (p.key,prior?.getD f.definitionId)
    if owners.isEmpty then none else
      some ({names := formals.get.filterMap fun _ k => owners.lookup k,offers} : OperandRelay)
  if path.closed then
    let node ← path.call?.get
    let (rows,_) ← read (if computed then some node else none) node.toIssuedCall [] {}
    return (forward #[],pure (batch rows))
  -- A relay of already chosen cells has no new column to read.
  -- Reissuing all its ancestor's choices here would combine this
  -- row with every other row in the same invocation.
  if let some parent := inherited? then
    let chosen := fun (p : Operand) => relay p && (input? links.get (operandText p)).any fun a =>
      !a.argument && Identifier.valid a.text
    if loops.isEmpty && given.all chosen then
      return (forward parent.offers,pure (#[carried],none))
  let quotes := requested.filterMap fun k =>
    let name := Frame.Family.roleKey k
    if peers.contains name then some (marker ("`" ++ name ++ "`")) else none
  let requested := (requested ++ quotes ++ holes.map operandText).eraseDups
  let offers := columnOffers path requested links paths loops bound inputs
  let offers := if !words.any relay then offers else inherited?.elim offers fun r =>
    (r.offers.toList ++ offers.toList).eraseDups.toArray
  -- The same issued call can occur under several enclosing selections.
  -- Only its named cells are shared. Other operands belong to this row.
  let cells := projected.map fun p => (p.key,operandText p,lexical p)
  let issue : OperandIssue := (path.root.definitionId,subject,path.steps,offers,cells,explicit)
  return (forward offers,do
    let choices ← match (← get).operandIssues[issue]? with
      | some rows => pure rows
      | none => do
        let mut seen : Seen := {}
        -- An empty override preserves the ordinary operand reading.
        let mut rows : IssuedSlots := #[[]]
        if computed then
          let keys := syntaxKeys path.root
          let varies := fun word => !(mentions keys {} word).isEmpty
          -- A supplied list or leading component can still change
          -- the name. Keep that reading beside the applied default.
          let inputs := if !path.optional then [] else path.marked?.toList.filter fun candidate =>
            candidate.get.any fun node =>
              node.headers.any (varies ·.text) || projected.any fun p =>
                let word := node.use.bindings.getD p.key (operandText p)
                let part := (word.splitOn "{(").head!
                varies part || (node.use.keys[p.key]?).any fun key =>
                  key.parameters.any fun (i,uses) => i < part.length && uses.any (suppliedOperand path.root)
          for call in guardedCall path true :: inputs do
            let some node := call.get | continue
            let some (fresh,all) := read (some node) node.toIssuedCall [] seen | continue
            -- The first assignment replaces the unfiltered lexical reading.
            rows := if seen.isEmpty then fresh else rows ++ fresh
            seen := all
        -- An open static parameter leaves its neighboring cells bound.
        -- Review that original row before trying caller assignments.
        else if path.root.parameters.any (fun p => p.input matches .capture .constant) then
          if let some node := (path.marked?.getD (path.guarded?.getD path.call?)).get then
            if let some (fresh,all) := read none node.inputCall [] seen then
              seen := all
              rows := rows ++ fresh
        if let some root := (CallPath.start path.root subject templates).call?.get then
          for (args,header?,symbols) in offers do
            let ambient? := header?.map fun text => Frame.ExpandedRow.mk text {number := path.root.firstLine}
            let some call := path.reissue root args ambient? | continue
            let some (fresh,all) := read none call symbols seen | continue
            seen := all
            rows := rows ++ fresh
        modify fun r => {r with operandIssues := r.operandIssues.insert issue rows}
        pure rows
    -- A helper's bare column and the caller's marked slot can
    -- carry different members through the same formula. Preserve
    -- this row's own reading if it still carries the caller's role.
    let held := fun k => (source? (marker k)).any fun site =>
      (argument? known (marker k)).any fun a =>
        let whole := a.site != site && (a.site == path.root.definitionId || a.spelling?.isNone)
        whole || a.spelling?.any fun h => h.openPart && (spellingPart? a h).isSome
    let own := computed && inherited?.isSome && choices[0]?.any (!·.isEmpty) &&
      projected.any fun p => formula (operandText p) && (holeNames (operandText p)).any held
    return batch (if own then #[[]] ++ choices else choices))
where
  formula (text : String) := text.contains '(' &&
    Frame.Logical.CodeScope.Formula.present (codeTokens f.definitionId text)

  suffixPart (word : String) :=
    let name := Source.memberName word
    (name.front.isDigit || name.front == '-') && Identifier.valid ("_" ++ name) true

  collect (node? : Option Invocation) (paired : Bool) (call : IssuedCall) (site : Frame.ExpandedRow)
      (params : Array Frame.TemplateFormal) (projections : List (Operand × Option Nat))
      (holes : List Operand) (lexical component : Operand → Bool) (mixed : Bool)
      (symbols : List String) (prior : Std.HashSet (List IssuedCell)) := do
    let file := path.root.file
    let cols := (node?.bind (·.inputHeaders?)).getD call.headers
    let books? := node?.map fun _ => b.issuedBooks file
    let residual := node?.isSome && !path.closed
    let guarded? := if residual || !path.closed && guardedRows cols then some path.root else none
    let headers := if path.multiple && !path.closed then cols.size else 0
    let (sites,tokens,_,_) ← (issuedSpelling file (cols.push site) headers true books? (guarded? := guarded?)).toOption
    let keys := if residual then syntaxKeys path.root else {}
    let bound := Thunk.mk fun _ =>
      let original? := path.call?.get <|> node?
      residualWords {path with call? := .pure original?} (original?.elim call (·.toIssuedCall)) sites
    let tokens := if paired && !path.closed then tokens.map (residualToken bound) else tokens
    let mut rows := #[]
    let static := (path.closed || paired) && params.any (fun p => p.input matches .capture .constant)
    let mut symbolic : Std.HashSet String := {}
    let mut seen := prior
    for i in [1:tokens.size] do
      unless tokens[i-1]!.text == "expand" do continue
      let (name,cursor) ← (Pass.finish reference {path := file,tokens,pos := i}).toOption
      guard (name.text == call.use.name)
      let (args,_) ← (Pass.finish (Frame.DeclarationFamily.operands params) cursor).toOption
      let mut slots ← projections.filterMapM fun (p,quoted?) => do
        let arg ← args.find? (·.key == p.key)
        -- Repeated components must agree. Their pattern is fixed even
        -- while the cell is open. A leading cell belongs to the caller.
        let occurs := fun (text t : String) => !(text.splitOn t).tail.isEmpty
        -- A lone open cell belongs to the caller. Keep its identity
        -- when another operand, an omitted copy or a relay can use it.
        if symbols.contains arg.text && inherited?.isNone &&
            target.operands.any (fun v => !omitted v && !v.input.captured && v.key != p.key) &&
            !args.any (fun v => v.key != p.key && occurs v.text arg.text) &&
            !target.operands.any (fun v => omitted v && !v.input.captured &&
              (mentions (syntaxKeys target.family) {} (operandText v)).contains p.key) then
          return some (p.key,none)
        let pattern := symbols.any (occurs arg.text)
        -- Syntax digits keep their spelling. Grouped or computed
        -- integers contribute their decimal value.
        let key := if pattern then renderedPattern arg.text else
          if arg.text.front == '`' && lexical p then Source.memberName arg.text
          else (Frame.primitiveCell? arg.text).elim arg.text toString
        let token := arg.site
        let row := sites[token.toSite.sourceLine-1]!
        -- A whole quote supplied by another column can name a
        -- different catalog. Leave its receiver both interpretations.
        if let some j := quoted? then guard (row.file == some f.file && row.number == f.firstLine+j)
        -- Keep an unfilled hole with its own row and supplier when
        -- another helper or a static branch may leave it unused.
        -- A receiver can add one pending mark around the entire hole.
        let hole := Frame.Family.bracedName arg.text && arg.text == operandText p &&
          match token.role with
          | .ordinary => true
          | .composed [(0,mark)] => mark.pending?.isSome && mark.width == arg.text.length
          | _ => false
        -- A single cell has one supplier. Keep the original arithmetic
        -- operand when its catalogs come from separate files.
        let mixedOrigins := pattern && Vive.Text.hasPair key ':' && (Source.memberParts? key).isNone &&
          let ts := arg.begin_.tokens.extract arg.begin_.pos arg.last.pos
          let home := fun (t : Token) => (Frame.ownerAt? sites t.toSite).elim file (·.file)
          (List.range ts.size).any fun j => ts[j+1]?.any (·.text == "::") && home ts[j]! != home token
        -- A list can carry a bare caller slot through a private column.
        let slot? := if !residual || keys.isEmpty then none else
          let bare := Source.memberName arg.text
          let slot := if Frame.Family.bracedName bare then bare else marker arg.text
          (input? keys slot).filter fun _ => suppliedToken path.root sites token
        let term := slot?.isSome || residual && !mixedOrigins && (formula key ||
          key.front == '{' && bound.get.values.contains key)
        let key := slot?.elim key marker
        let named := pattern && !mixedOrigins || Identifier.valid key || suffixPart key ||
          (quoted?.isSome || paired && key.front == '`') && Identifier.valid (Source.memberName key) true
        -- The caller already carries a list or expression and the
        -- origins of its parts. Bind the other cells on this row.
        if !term && !named && !Frame.Family.bracedName key &&
            (key.front == '[' || !Identifier.valid (Frame.Family.roleKey (operandText p))) then return none
        guard (hole || term || !holes.any (·.key == p.key) && named)
        -- This unfilled input belongs to the caller. Its receiving
        -- row cannot supply a private catalog for that spelling.
        if hole && !path.closed && (quotedInput? inputs arg.text).isSome &&
            (Frame.ownerAt? sites token.toSite).isNone then return some (p.key,none)
        -- Worker signatures are keyed by the supplying declaration.
        let issued := fun (v : Operand) =>
          let line := sites[v.site.toSite.sourceLine-1]!.number
          (Frame.ownerAt? sites v.site.toSite).elim (file,line) fun owner =>
            owner.inputs?.elim (owner.file,line) (·.definition)
        let site := issued arg
        if term then
          -- A failed open list leaves its column unbound. Keep the
          -- original operand instead of exposing a private address.
          if key.contains Identifier.privatePrefix.front && occurs key Identifier.privatePrefix then return none
          return some (p.key,some {site,text := key})
        let alternate := marker p.key
        let part? := if !mixed || projections.any (fun entry => entry.1.key == alternate) then none else
          args.find? (·.key == alternate)
        -- A whole input can keep its literal name while its hole
        -- supplies a different column or declaration.
        let value : Fixed := if component p then
            {site := f.definitionId,text := operandText p,literal := true,
             spelling? := some {whole? := some (site,arg.text),exact := true}}
          else {site,text := key,emitted := pattern && key.front == '{' ||
              !path.closed && (Frame.ownerAt? sites arg.site.toSite).isNone,literal := !hole}
        let value := part?.elim value fun part =>
          -- A whole quote resolved to a column keeps that cell.
          if (operandText p).front == '`' && arg.text.front != '`' ||
              arg.text == part.text && site == issued part || pattern && renderedPattern part.text == key then value else
          {value with text := arg.text,spelling? := some {whole? := some (issued part,part.text),openPart := true}}
        return some (p.key,some value)
      if slots.isEmpty then continue
      if static then
        for p in args do
          unless (p.input matches .capture .constant) && !omitted p do continue
          -- A public override can still activate the other arm.
          -- Evaluate a fixed neighbor in the scope of its own token.
          let varies := !path.closed && tokens.any (suppliedToken path.root sites) p.begin_.pos p.last.pos
          let term := operandText p
          let result? := if varies then none else integerDigits? term <|> if path.closed then none else
            let home := suppliedOrigin file sites p.site
            let env := {codes := .pure (.ok (b.issuedBooks home.1)) : Frame.StaticWord.Scope}
            (Frame.StaticWord.initializer env home.1 (codeTokens home term).pop p.site.toSite).toOption
          let some text := result? |
            -- A supplied word or its local copy overrides the default
            -- only on this row. The other rows keep their fixed tests.
            if varies || !path.closed && path.supplied p.key then slots := (p.key,none) :: slots
            else symbolic := symbolic.insert p.key
            continue
          slots := (p.key,some {site := f.definitionId,text,literal := true,issuedWord := true}) :: slots
      let (repeat_,all) := seen.containsThenInsert slots
      if repeat_ then continue
      seen := all
      rows := rows.push slots
    -- A closed branch can omit the invocation in every row.
    guard (!rows.isEmpty || path.closed && !tokens.pop.any (fun t => t.toSite.sourceLine == sites.size))
    -- A number and its syntax operand are tied to the same row.
    -- Leave mixed columns to the caller's lexical operand reader.
    rows := if symbolic.isEmpty then rows else
      rows.map fun slots => slots.filter fun (k,_) => !symbolic.contains k
    return (rows,seen)

/-- A protected column in the caller can fill a hole in a lexical
    name. An explicit slot bound in a separate row hides that spelling. -/
private def callerComponent (loops : List Frame.Family) (related : List String) (input term : String) :=
  let key := Frame.Family.roleKey input
  let slot := term.front == '{'
  let binds := fun n => loops.any fun row => row.names.contains n && !row.names.contains input
  -- The caller may supply a protected column before this input
  -- resolves to a separate slot in the helper's row.
  if (slot || term == input) && loops.any (fun l => l.names.contains term && hasPeer l term key) then true
  else if !related.contains input then
    term == input && related.contains (marker input) ||
      slot && marker input == term && !related.contains term
  else if input.front == '{' then
    term != input && (if related.contains term then related.any (·.front != '{') else slot)
  else
    (if slot then !binds term else term == input || binds term) &&
      !binds (marker input) && !binds (marker key)

private def heldHole (known : Captured) (name : String) :=
  known[name]?.join.any (fun a => a.spelling?.any fun h => h.component && h.openPart)

private structure SpellingSlots where
  members : List Operand := []
  columns : List Operand := []
  alternatives : MemberPath := []
  components : List String := []
  lexicalNames : Keys := {}
  privateSlots : Keys := {}

/-- A helper can use one argument as a whole member or as the
    start of a longer name. Read those choices from the operand's row. -/
private def spellingSlots (f : Frame.DeclarationFamily) (call : NestedUse)
    (known : Captured) (links : Thunk Links) (loops : List Frame.Family) (nested : Bool) : SpellingSlots := Id.run do
  let inspect := fun (match_ : String → Bool) => nested || call.operands.any fun p =>
    omitted p && match_ p.text ||
      if let .capture (.value (some ty)) := p.input then match_ ty.val else false
  let words := call.operands.filter (fun p => !omitted p && !p.input.captured)
  -- A leaf can still consume a hole assigned by an earlier invocation.
  unless inspect (·.contains '{') do
    let supplied := fun key => heldHole known key && !loops.any (·.names.contains key)
    return {components := (words.filter (supplied ∘ operandText)).map (·.key)}
  let some word := words.head? | return {}
  let joined := fun (leading : Bool) (s : String) => s.contains '}' &&
    ((lex f.file s 1).toOption.map Frame.rowTemplate).any (fun ts => ts.any fun t =>
      if leading then t.text.front == '{' && !Frame.Family.bracedName t.text
      else t.text.front != '{' && t.text.contains '{')
  let suffix := Thunk.mk fun _ => inspect (joined false)
  let leading := Thunk.mk fun _ => inspect (joined true)
  let names := loops.flatMap (·.names.toList)
  let role := Frame.Family.roleKey
  let named := names.any fun n => n.front == '{' && (input? known n).isSome
  let mut members := #[]
  let mut alternatives : MemberPath := []
  let mut privateSlots : Keys := {}
  let mut lexicalNames : Keys := {}
  let mut components := []
  for p in words do
    let n := operandText p
    let key := role n
    if !Identifier.valid key true then continue
    let supplied := (input? known n).isSome
    let syntax? := if f.statements then f.parameters.find? (fun a => !a.input.captured && role a.key == key) else none
    let related := if f.statements then names.filter (fun col => role col == key) else []
    -- A caller's list can supply the member of a quoted column.
    -- Its written name can also remain literal in the helper.
    if nested && n.front == '`' && loops.any (fun l => (l.rows.isEmpty || l.argument?.isSome) &&
        (l.names.contains key || l.names.contains (marker n))) then
      unless alternatives.any (·.1 == n) do alternatives := (n,some (f.definitionId,marker n)) :: alternatives
    -- A fixed protected hole keeps its input beside an ordinary column.
    if n.front == '{' && n.contains '`' && related == [marker key] &&
        syntax?.any (fun a => marker a.key == n) &&
        !(input? links.get n).any (·.argument) then continue
    -- An unbound quote keeps its lexical name. A later helper
    -- can bind it again, so also retain the original column.
    if n.front == '`' && !related.isEmpty && related.all (·.front == '{') && !supplied &&
        syntax?.isNone && !f.locals.keys.contains key && !f.locals.keys.contains n then
      lexicalNames := lexicalNames.insert p.key (if nested then n else key)
      if !nested then continue
    if nested then
      let distinct := fun (k : String) => k.front == '{' || k != n && marker k != n
      if let some slot := related.find? (fun k => distinct k && (input? known k).isNone) then
        privateSlots := privateSlots.insert p.key slot
        if !supplied && related.length == 1 && slot.front == '{' then
          if slot != n then
            members := members.push {p with text := slot}
            unless alternatives.any (·.1 == n) do alternatives := (n,none) :: alternatives
          continue
    let wrapped := n.front == '`' && related.contains (marker key) && related.contains (marker n)
    -- A private column keeps its identity even when another input is open.
    if !supplied then
      if let some slot := syntax?.bind (fun a => privatePiece? related a.key n) then
        members := members.push {p with text := slot}
        continue
    if syntax?.isNone && !supplied && !related.isEmpty then
      if n.front == '{' || n.front == '`' && related.contains n then continue
      let quoted := "`" ++ key ++ "`"
      let bare := f.locals.keys.contains key || related.contains quoted && related.contains (marker key)
      let protected_ := f.locals.keys.contains quoted
      if !bare && protected_ && n == key then continue
      if Frame.Family.bracedName p.key && !(n == quoted && bare && !protected_ ||
          (bare || protected_) && (suffix.get || n == quoted && leading.get)) then continue
      let name := if n == quoted && bare && !protected_ then key else n
      let holes := if !bare && protected_ then related.filter (·.front == '{') else [marker name]
      if let some k := (holes ++ [name,quoted]).find? related.contains then
        let k := if k == quoted && !protected_ && bare then key else k
        if k != n then members := members.push {p with text := k}
      continue
    -- A fixed input selects its sole bare column unless the earlier
    -- row already paired the supplied spelling with its exact hole.
    let fixedBare := related == [key] && syntax?.any (·.key == key) && (n == key || n == marker key) &&
      !(argument? known key).any (fun a => a.privateColumn? == some (marker a.text))
    if (fixedBare || related == [n] && n.front == '{') &&
        !(input? links.get n).any (·.argument) then continue
    -- A protected operand can reach this call before a row binds
    -- it again. Keep both the supplied name and the selected cell.
    let arg? := argument? known n <|> if n.front != '{' then none else
      syntax?.bind fun a => (argument? known a.key).filter (·.privateColumn?.isSome)
    let fixedQuote := n == key && arg?.any (·.text.front == '`') &&
      related.contains (marker n) && !(input? links.get n).any (·.argument)
    let prior? := arg?.filter fun a => !related.isEmpty &&
      (a.privateColumn?.isSome && n.front == '{' || related.any (·.front != '{') || suffix.get)
    let selected? := prior?.bind fun a =>
      if a.privateColumn?.isSome && n.front == '{' && related.contains n && a.text.front == '`' then
        some (a.site,a.text)
      else a.spelling?.bind Spelling.whole? <|>
        if fixedQuote then some (a.site,role a.text)
        else if a.literal then some (a.site,a.text) else none
    let forwarded := prior?.any (fun a => a.spelling?.any Spelling.component)
    if forwarded then components := p.key :: components
    else if let some a := syntax? then
      let varies := fun k => (links.get[k]?).any (·.argument)
      -- Another input can change which bare name the column shadows.
      -- The exact hole reads the selected cell even then.
      if varies a.key && (callerComponent loops related a.key n ||
          !supplied && !related.isEmpty && loops.dropLast.any (fun l =>
            l.rows.any (fun row => row.any (fun cell => role cell == key))) ||
          a.key.front != '{' && n != marker a.key && related.contains (marker a.key) &&
          f.parameters.any (fun q => !q.input.captured && q.key != a.key && varies q.key)) then
        components := p.key :: components
    let rebound := forwarded || selected?.isSome
    -- If the input resolves to its own named slot, an exact bare
    -- peer in the same tuple cannot select that slot as a member.
    if !rebound && syntax?.any (fun a => a.key.front == '{' && a.key != n &&
        loops.any (fun l => l.names.contains n && l.names.contains a.key)) then continue
    if !rebound && Frame.Family.bracedName p.key &&
        (syntax?.isSome && related.length ≤ 1 || related.isEmpty) then continue
    if !supplied && n == key && (syntax?.isSome || related.length ≤ 1) then
      -- Matching the input's own column already varies this bare
      -- argument between its lexical name and the selected cell.
      if related.length == 1 && related.any (fun k => known.contains k || known.contains (marker k)) then continue
      -- An unrelated protected slot leaves a private name fixed.
      if related.contains n &&
          related.all (fun k => k == n || k.front == '{' && k != marker n && !known.contains k) then continue
    let protected_ := syntax?.isNone && n.front != '{' &&
      related.any (fun c => c.contains '`' != n.contains '`')
    if protected_ || rebound || related.length > 1 && related.any (· != key) ||
        !supplied && n.front != '{' && related.any (·.front == '{') then
      let member := if n.front == '{' && related.contains n && syntax?.any (·.key == n) then n else marker key
      members := members.push {p with text := member}
      unless alternatives.any (·.1 == n) do
        let lexical := protected_ || wrapped && !related.contains n && !related.contains key
        alternatives := (n,if lexical then some (f.definitionId,key) else selected?) :: alternatives
      continue
    -- A fixed quote sent bare keeps its earlier member.
    -- The braced column supplies the explicit hole.
    if fixedQuote then continue
    let value := arg?.elim key (·.text)
    let alias? := names.find? fun k =>
      (input? known k).isNone && (if supplied then
        key != value && (!f.statements || k.front == '{') && Frame.Family.roleKey k == value &&
          (!f.statements || !anchoredOperand known links n k)
      else n.front != '{' && Frame.Family.roleKey k == key &&
        (!f.statements || k.front != '`' || n.front == '`'))
    if let some a := arg? then
      if alias?.any (fun k => k.front == '{' && (k.contains '`' || n.front == '{')) then
        unless alternatives.any (·.1 == n) do alternatives := (n,some (a.site,a.text)) :: alternatives
    let term := alias?.getD (if named && n.front != '{' then marker n else n)
    if term != n then members := members.push {p with text := term}

  let columns := if !leading.get then [] else names.filterMap fun k =>
    if !Identifier.valid k true || f.statements && !known.contains k ||
        words.all (fun a => Frame.Family.roleKey (operandText a) == k) then none else
      some {word with text := k,key := k}
  return {members := members.toList,columns,alternatives,components,lexicalNames,privateSlots}

/-- Each forwarded member can use its raw argument or lexical name.
    Combine choices only for inputs the helper reads together. -/
private def memberPaths (alternatives : MemberPath) (joint : Thunk (List (List String))) : Array (Bool × MemberPath) := Id.run do
  let mut paths : Array (Bool × MemberPath) := #[(true,[])]
  for (name,prior?) in alternatives do
    let root := Frame.Family.roleKey name
    let compatible := paths.filter fun (_,path) => path.isEmpty || joint.get.any fun group =>
      group.contains root && path.all (fun p => group.contains (Frame.Family.roleKey p.1))
    for text? in (if prior?.isSome then #[none,prior?] else #[none]) do
      paths := paths ++ compatible.map (fun (_,path) => (false,(name,text?) :: path))
  return paths

/-- Read an interpolated slot and any completed name that can bind to
    the selected column. Their spellings come from the same row. -/
private def rowSpelling (f : Frame.DeclarationFamily) (args : List Operand) (known : Captured) (links : Thunk Links)
    (open_ : Bool) (alternatives path : MemberPath) (members columns : List Operand) (components : List String)
    (p : Operand) : Option Spelling :=
  let site := f.definitionId
  let raw := (args.find? (·.key == p.key)).elim p.text operandText
  let name := Frame.Family.roleKey raw
  let whole? := members.findSome? fun m => do
    guard (m.key == p.key)
    let prior? := path.find? (·.1 == raw)
    let (owner,text) ← prior?.elim (some (site,m.text)) Prod.snd
    -- Keep a quoted row's open member through further helper calls.
    if prior?.isSome && Frame.Family.bracedName text && (Frame.Family.unbraced text).front == '`' then
      return (owner,text)
    -- A selector can forward another input's default. Keep the
    -- original slot open when the row did not select a member.
    let rebound := Frame.Family.roleKey text != name
    if rebound && (input? links.get text).any (·.argument) then
      return (owner, marker text)
    let text := if !rebound then text else
      ((argument? known text).filter (·.site.1 == owner.1)).elim text (·.text)
    guard (text.front != '{' && (text != p.text || owner != site ||
      (argument? known text).any (fun a => a.text.front == '`' && Source.memberName a.text == text)))
    return (owner,text)
  let openPart := open_ && p.text != raw && (input? links.get raw).any (·.argument)
  let late := columns.filterMap fun col => do
    guard (col.key != name && col.key != col.text)
    let selected := (argument? known col.text).elim (site,col.text) (fun a => (a.site,a.text))
    if (links.get[col.key]?).any (·.argument) then
      guard (open_ && p.text != raw && p.text == col.text)
      return (none,selected)
    let name := (argument? known col.key).elim col.key (·.text)
    let value := (argument? known raw).elim raw (·.text)
    guard (if openPart then col.text == p.text else name != value && name.startsWith value)
    return (some name,selected)
  let component := components.contains p.key
  if late.isEmpty && whole?.isNone && !component then none else
    -- Preserve the supplying scope when the same name is bound again.
    let exact := whole?.any (·.1 == site) && !alternatives.any (·.1 == raw) &&
      (raw.front != '`' || known.contains raw ||
        !known.contains name && (raw != p.text || f.locals.keys.contains name))
    -- A marked input can carry a caller's hole beside the local row.
    let hole := component && (Frame.Family.bracedName p.key || heldHole known raw)
    some {whole?,late,component,exact,openPart := hole || openPart && !late.isEmpty}

private def inputBindings (f : Frame.DeclarationFamily) (b : Review) (passed : Captured)
    (links : Thunk Links) (known : Thunk Captured) (closed : Bool) :=
  if !f.parameters.any (·.input.captured) then known.get else
  let inputs := f.parameters.foldl (init := passed) fun args p =>
    if !p.input.captured then args else
    let key := Frame.Family.unbraced p.key
    let name := Source.labelName key
    -- A quoted count is still a lexical name in a type position.
    let fixed? := if (p.input matches .capture .constant) && key.front != '`' then
      links.get[p.key]?.bind (fun a => if a.argument then none else integerDigits? a.text) else none
    args.insert p.key (some {site := f.definitionId,text := fixed?.getD name,literal := fixed?.isSome})
  fixedInputs f b inputs closed

/-- Equal substituted names can have different lexical bindings. -/
private def reportOperand (row : Json) (field source text : String) :=
  let row := row.setObjVal! field (.str text)
  if source == text then row else row.setObjVal! "source" (.str source)

/-- Bind the controls around a use to retain only surviving row positions. -/
private def reachedRows? (b : Review) (f : Frame.DeclarationFamily) (scopes : Thunk Scopes)
    (line : Nat) (loops : List Frame.Family) (supplied := false)
    (depth? : Option Nat := none) : Option (Array Bool) := do
  let depth := depth?.getD 0
  let column ← loops[depth]?
  guard (column.rows.size > 1 && (supplied || column.argument?.isNone))
  let path ← b.callPath?
  let sites ← Scopes.columnLines? scopes line loops true (catalogs := supplied)
  guard (sites.any fun j => Frame.FamilyDirective.control? f.body[j]!.toSubstring.trimLeft == some "if")
  -- An open cell must parse as a name beside the column that fixes the guard.
  let node ← (path.symbolic?.getD (path.marked?.getD path.call?)).get
  let call := node.inputCall
  -- Only the headers decide whether this statement issues. Its operand can
  -- depend on an open name that cannot be evaluated before the guard.
  let columns := scopes.get.inputColumns f line sites (statement := false)
  let rows ← (call.rows columns #[line]).toOption
  let headers := rows.toList.zipIdx.reverse.filter fun (r,_) =>
    Frame.FamilyDirective.control? r.text.toSubstring.trimLeft == some "for"
  let (_,j) ← headers[depth]?
  let file := path.root.file
  let (_,tokens,_) ← (issuedCells file rows 0 true (some (b.issuedBooks file))).toOption
  let mut reached : Array Bool := #[]
  for t in tokens do
    if t.line == j+1 && t.text == "<indent>" then reached := reached.push false
    if t.line == rows.size && t.text != "<eof>" then reached := reached.set! (reached.size-1) true
  let size := column.rows.size
  guard (!reached.all id)
  if reached.size == size then return reached
  -- An enclosing iteration can issue the same fixed column several
  -- times. Narrow it only if every iteration selected the same rows.
  guard (depth?.isSome && reached.size % size == 0)
  for i in [size:reached.size] do
    guard (reached[i]! == reached[i % size]!)
  return reached.extract 0 size

private structure PricedList where
  prices : Constants
  selected : Array (Array String)
  rows : Std.HashMap Nat (Array (Array String))

/-- Follow the original cells before a code label reduces to a number. -/
private def columnPrices (tuples : Array OperandScope) (b : Review) (f : Frame.DeclarationFamily) (groups : Thunk Scopes)
    (calls : List GuardCall) (p : Operand) (arg : Link) : Option PricedList := do
  guard (f.statements && (p.input matches .text) && arg.text.front == '[' && !arg.reads.isEmpty)
  let scopes := groups.get
  let margins := workerMargins f scopes
  let owner? := arg.tuple?.bind fun (i,text) => tuples[i]?.map (·,text)
  -- Even before an open field binds, a supplied literal list has
  -- known positions. Use those positions for the same guard decisions.
  let written := Core.deferredIndex fun _ => scopes.groups.map fun g =>
    Core.deferredIndex fun _ => do
      let (owner,text) ← owner?
      guard (g.rows?.isNone && text.front == '[' && text.contains '.')
      let loop ← g.loops.head?
      let ordinal := match loop.sites with
        | .common _ (some _) => 1
        | _ => 0
      let width := loop.names.size - ordinal - (g.aliases?.getD #[]).size
      let tokens := Frame.rowTemplate (codeTokens owner.family.definitionId text)
      let rows ← TemplateDeclarations.literalRows width {path := owner.family.file,tokens}
      return (rows,ordinal)
  let mut reached : Std.HashMap Nat (Array (Std.HashSet String)) := {}
  for text in f.body, i in [:f.body.size] do
    let some index := scopes.sites[i]? | continue
    if margins[index]!.isNone then continue
    let scope := scopes.groups[index]!
    if scope.loops.isEmpty then continue
    let keys := staticKeys scope.bindings
    let bindings := scopes.words.getD index []
    -- A binder consumes its initializer in the preceding environment.
    let text := (bindings.find? (·.1 == i)).elim text (·.2.2)
    let mut used := mentions keys {} text
    if Vive.Text.hasPair text '.' then
      for call in calls do
        if call.site == i then used := call.inputs.foldl (mentions keys) used
    let mut group := index
    let mut site := i
    for _ in [:index] do
      let g := scopes.groups[group]!
      if used.isEmpty || g.loops.isEmpty then break
      for (j,name,_) in scopes.words.getD group [] do
        if j < site then used := used.erase name
      if g.loops.length > scopes.groups[g.parent]!.loops.length then
        let some loop := g.loops.head? | break
        if Frame.Family.roleKey g.dependency == Frame.Family.roleKey p.key then
          let selected := loop.names.toList.map Frame.Family.unbraced |>.filter used.contains
          unless selected.isEmpty do
            let loop := if !loop.rows.isEmpty then loop else
              (written.get[group]?.bind (·.get)).elim loop fun (rows,_) => {loop with rows}
            let mask? := if scope.loops.length != g.loops.length || index == group then none
              else reachedRows? b f groups i (loop :: scope.loops.tail) true
            let earlier := reached.getD group (Array.replicate loop.rows.size {})
            reached := reached.insert group (earlier.mapIdx fun n keys =>
              if mask?.all (·[n]!) then keys.insertMany selected else keys)
        for name in loop.names do used := used.erase (Frame.Family.unbraced name)
      site := g.site
      group := g.parent
  let mut cells : Std.HashSet String := {}
  let mut shown : Std.HashMap Nat (Array (Array String)) := {}
  let mut selected : Array (Array String) := #[]
  for g in scopes.groups, index in [:scopes.groups.size] do
    unless Frame.Family.roleKey g.dependency == Frame.Family.roleKey p.key do continue
    let some loop := g.loops.head? | continue
    let source := if p.text.front == '[' then p.text else arg.text
    let some (rows,ordinal) := writtenCells? g f.definitionId source <|> (written.get[index]?.bind (·.get)) | continue
    let used := reached.getD index #[]
    let mut prices : Std.HashSet (Nat × Nat) := {}
    for row in rows, i in [:rows.size] do
      for key in loop.names, j in [:loop.names.size] do
        if j >= ordinal && used[i]?.any (·.contains (Frame.Family.unbraced key)) then
          let aliases := g.aliases?.getD #[]
          let width := loop.names.size - aliases.size
          let slot := if j < width then j else aliases[j-width]!
          if slot < ordinal then continue
          prices := prices.insert (i,slot-ordinal)
          for parts in operandGroups row[slot-ordinal]! true (spelled := true) do
            let name := String.join parts.toList
            if cells.contains name then continue
            cells := cells.insert name
            -- The operand reader priced the selected field in its
            -- supplier. A cell can still spell the input, e.g. source.low.
            if name.contains '.' && !name.contains ':' then
              if let some (owner,_) := owner? then
                let fields := suppliedCode b owner.family.definitionId (.pure owner.early) name
                cells := cells.insertMany ((constants fields).map Prod.fst)
    -- A private sibling must not re-enter through the expanded rows.
    if let some actual := g.rows? then
      let display := actual.mapIdx fun i row => row.mapIdx fun j cell =>
        let name := rows[i]![j]!
        if !prices.contains (i,j) && Vive.Text.hasPair name ':' then "_" else cell
      shown := shown.insert g.site display
    -- A map of prices cannot distinguish a reversed or repeated row.
    -- Several loops can read different columns of this same list.
    let prior := selected
    selected := (g.rows?.getD rows).mapIdx fun i row => row.mapIdx fun j _ =>
      if prices.contains (i,j) then rows[i]![j]! else (prior[i]?.bind (·[j]?)).getD "_"
  guard (!selected.isEmpty)
  return {prices := arg.reads.filter (fun (name,_) => cells.contains name),rows := shown,selected}

/-- A public range can keep a lexical name while replacing earlier
    inputs. Replay distinct gaps of the slots that reached each selector. -/
private def partialAssignments (path : CallPath) (call : Invocation)
    (selected : Array (Std.HashSet String)) (init : α) (visit : α → Invocation → α) : α := Id.run do
  let params := path.root.parameters
  let slots := (Array.range params.size).filter fun i =>
    !params[i]!.input.captured && params[i]!.default?.isSome
  if selected.isEmpty || slots.size < 2 then return init
  let labels : Frame.Substitution.Bindings := slots.foldl (init := {}) fun labels i =>
    let key := params[i]!.key
    let n := Frame.Family.roleKey key
    ((labels.insert key n).insert n n).insert ("`" ++ n ++ "`") n
  -- Group defaults by the selector they supply. The empty range
  -- and the complete range already have their own projections.
  -- Another input may enable the arm or determine a captured word.
  let test := fun (row : String) => Frame.FamilyDirective.control? row.toSubstring.trimLeft == some "if"
  let derived := call.openValues.keys.any (·.startsWith Frame.privateStem)
  let guarded := derived || call.use.family.body.any test || call.headers.any fun row => test row.text
  let mut ranges : Std.TreeSet (Nat × Nat) := {}
  for inputs in selected do
    let mut needed := inputs
    for i in slots.reverse do
      if needed.contains (Frame.Family.roleKey params[i]!.key) then
        needed := mentions labels needed params[i]!.default?.get!
    let active := slots.filter fun i => needed.contains (Frame.Family.roleKey params[i]!.key)
    for i in [:active.size] do
      for j in [i:active.size] do
        let whole := i == 0 && j+1 == active.size
        let different := active[i]! != slots[0]! || active[j]! != slots.back!
        if !whole || guarded && different then ranges := ranges.insert (active[i]!,active[j]!)
  if ranges.isEmpty then return init
  let some root := path.initial.get | return init
  let args := params.map fun p => if p.input.captured then p.key else marker p.key
  let mut out := init
  for (first,last) in ranges.toList do
    let given := (args.extract 0 first).push ".." ++ args.extract (last+1) args.size
    if let some alt := path.reinvoke root given.toList (fixed? := some params[first]!.key) then
      out := visit out alt
  return out

private structure OperandSelections where
  /-- Deduplicate an imported name only within its supplying module. -/
  layouts : List (String × TypeSelection) := []
  /-- An emitted property is reviewed by its individual call. -/
  rowProperty := false
  direct : Observed := []
  columnTypes : List IndexedRead := []

/-- A syntax operand may end with only part of a qualified name. Read
    the complete selector from the tokens issued to the callee. -/
private def insertedSelections (f : Frame.DeclarationFamily) (b : Review)
    (links : Links) : OperandSelections := Id.run do
  let syntax_ := f.parameters.any fun p => !p.input.captured && links.contains p.key
  unless syntax_ || f.parameters.any (fun p => p.input matches .capture .constant) do return {}
  let some path := b.callPath? | return {}
  let guardedColumn := !path.closed && path.selected && path.call?.get.any fun c =>
    c.headers.any fun r => Frame.FamilyDirective.control? r.text.toSubstring.trimLeft == some "if"
  unless syntax_ || guardedColumn do return {}
  let member := fun (text : String) => text.contains '.' || Vive.Text.hasPair text ':'
  let attached := f.body.any fun row =>
    (member row || guardedColumn && row.contains '<') && !Frame.FamilyDirective.invokes row.toSubstring
  let offered := f.parameters.any fun p =>
    p.default?.any member || !p.input.captured && links[p.key]?.any fun a =>
      !Identifier.valid (Frame.Family.roleKey a.text) && a.text.toNat?.isNone
  unless attached || offered || path.root.parameters.any (fun p => !p.input.captured && p.default?.any member) do return {}
  let guarded? := path.guarded?.map fun _ => path.root
  let mixed := (path.root.parameters.filter fun p => !p.input.captured && p.default?.isSome).size > 1
  let file := path.root.file
  let bound := fun (headers : Array Frame.ExpandedRow) => headers.toList.flatMap fun row =>
    if Frame.FamilyDirective.control? row.text.toSubstring.trimLeft != some "for" then [] else
    (columnBinders file ((lex file row.text 1).toOption.getD #[])).map Frame.Family.roleKey
  -- Retain the operand of a static binding before it becomes digits.
  let predicates := f.body.any fun line =>
    Frame.FamilyDirective.control? line.toSubstring.trimLeft == some "let"
  let empty : OperandSelections × Array (Std.HashSet String) := ({},#[])
  let rec project (track : Bool) (forwarded? : Option Invocation) (ambient : Bool) (invoked : Invocation) :
      OperandSelections × Array (Std.HashSet String) := Id.run do
    unless ambient || syntax_ do return empty
    let call := invoked.withConstants path.root
    let some site := call.site? | return empty
    let u := call.use
    -- Captures run on entry. Read a syntax default only where the body uses it.
    let initial := {u with omitted := u.omitted.filter (·.captureIndex?.isSome)}
    let setup := (initializerRows {call with use := initial} site).1
    let mut rows := setup
    let mut nextRow := 0
    for line in f.body, j in [:f.body.size] do
      if j < nextRow then continue
      let invoke := Frame.FamilyDirective.invokes line.toSubstring
      if invoke then nextRow := Frame.FamilyBody.groupEnd f.body j 0 true
      let a := u.atLine j call.scopes.get
      let .ok row := f.expandRow j a.bindings call.pad a.keys u.privateRoots | return empty
      -- The callee prices its own operands. Keep the caller's guard nonempty.
      rows := rows.push (if invoke then
        {row with text := row.text.take (Frame.FamilyBody.padding row.text) ++ "_"} else row)
    let books := b.issuedBooks file
    -- A column copying a static word needs its role before issuance.
    -- Ordinary guards still test the original cells.
    let words := forwarded?.elim invoked.openValues (·.openValues)
    let assigned := if !ambient then #[] else rows.filterMap fun row => do
      guard (Frame.FamilyDirective.control? row.text.toSubstring.trimLeft == some "let")
      let raw ← (lex file row.text.trimLeft 1).toOption
      let (key,_) ← (Frame.StaticWord.binder file (Frame.rowTemplate raw) 0).toOption
      return key
    let words := assigned.foldl (init := words) fun m key => m.insertIfNew key key
    let node := if ambient then {invoked with openValues := words} else invoked
    let .ok (sites,ts,_,_) := issuedSpelling file rows call.headers.size true (some books) (some node) guarded?.isNone guarded?
      (predicates := predicates) | return empty
    let names := Thunk.mk fun _ =>
      let refs := residualWords path call sites
      if refs.isEmpty then refs else
      match path.marked?.bind (·.get) with
      | none => refs
      | some alt =>
        -- An earlier capture may be absent from the current row.
        -- Its local copies still share one open word in this projection.
        let copies := alt.openValues.fold (init := (#[] : Array (String × String × String))) fun out name key => Id.run do
          if name == key || !key.startsWith Frame.privateStem then return out
          let target := Frame.privateSymbol name
          let some here := refs[target]? | return out
          return out.push (target,key,here)
        -- Private addresses change with line shifts. Choose a shared
        -- slot by operand identity, independent of hash table order.
        let slots := copies.foldl (init := ({} : Frame.Substitution.Bindings)) fun known (_,key,here) =>
          let before := known.getD key here
          known.insert key (if here < before then here else before)
        copies.foldl (init := refs) fun out (target,key,here) =>
          out.insert target (refs.getD (Frame.privateSymbol key) (slots.getD key here))
    let ts := ts.map (residualToken names)
    -- Apply a guard to the original cells before reopening forwarded words.
    let ts := forwarded?.elim ts (·.residualTokens ts)
    -- A selected row stores a qualified word in a single cell.
    let ts := ts.flatMap fun t =>
      if !t.text.endsWith ")}" && Frame.Family.pathCell t.text true then (Frame.Selector.parts t t.text t.role 0 []).toArray else #[t]
    let ts := if ts.any (·.text == "{") then computedNames books {} (fun _ => false) (Frame.rowTemplate ts) else ts
    -- A column passed by an enclosing call retains its own source line.
    let inserted := fun (t : Token) =>
      let pos := t.toSite
      pos.sourceLine ≤ call.headers.size || sites[pos.sourceLine-1]?.any fun row =>
        let source := row.token pos.sourceColumn
        source matches .bound .. || (row.inputOffsets source pos.sourceColumn t.width).any fun n =>
          row.token (pos.sourceColumn+n) matches .bound ..
    -- A type application can have open name components. Keep token
    -- positions for shape recognition and use the original selector for lookup.
    let shape := if !ts.any (·.text.contains '{') then ts else
      let args := ts.map fun t => if t.text.contains '{' then {t with text := "T",role := .ordinary} else t
      Frame.RowBinding.typeShape args (Frame.Dimension.uses args)
    -- Open loop binders use the same private spelling as static words.
    let columns := Thunk.mk fun _ => bound call.headers
    let captured := fun (k : String) =>
      k.startsWith Frame.privateStem && words.contains k &&
      (!columns.get.contains k || assigned.contains k)
    let supplies := fun (needed : Std.HashSet String) (t : Token) => Id.run do
      let pos := t.toSite
      let some row := sites[pos.sourceLine-1]? | return needed
      let source := row.token pos.sourceColumn
      let mut out := needed
      for n in 0 :: row.inputOffsets source pos.sourceColumn t.width do
        let col := pos.sourceColumn+n
        for (site,part) in (row.token col).operandUses row col do
          if site != path.root.definitionId then continue
          match part with
          | .supplied key | .selected (some key) => out := out.insert (Frame.Family.roleKey key)
          | _ => continue
      return out
    -- An unbound iteration leaves its header and column holes in the
    -- token stream. The statement plan binds its possible keywords.
    let deferred := Thunk.mk fun _ => Id.run do
      let mut lines : Std.HashSet Nat := {}
      if invoked.openValues.isEmpty then return lines
      let body := rows.map (·.text)
      for t in ts, i in [:ts.size] do
        if i > 0 && ts[i-1]!.line == t.line || lines.contains t.line then continue
        unless t.text == "static" || t.text.contains '{' || invoked.openValues.contains t.text do continue
        let j := t.line-1
        let (first,.ok head) := columnHeader file 1 body j invoked.openValues.contains | continue
        let some sep := iterationSeparator? head invoked.openValues.contains | continue
        if head[0]!.text == "static" && (head[1]!.text matches "for" | "expand") && head[sep]!.text == "in" then continue
        let margin := Frame.FamilyBody.padding body[j]!
        let stop := Frame.FamilyBody.nextStart body
          (fun row => Frame.FamilyBody.content row && Frame.FamilyBody.padding row ≤ margin) first
        for line in [first:stop] do lines := lines.insert (line+1)
      return lines
    let mut needed : Array (Std.HashSet String) := #[]
    let mut direct := []
    let mut columnTypes := []
    let mut layouts := []
    let mut rowProperty := false
    for i in [:ts.size] do
      if predicates && ts[i]!.line ≤ call.headers.size then continue
      if i > 0 && (ts[i-1]!.text matches "." | "::") then continue
      let (word,label?,endName) := selectorAt ts i
      -- Type arguments can separate an issued name from its property.
      -- Keep their own token sites for independent layout selections.
      let endArgs := if label?.isSome then endName else
        (ts[endName]?.bind (Parser.applicationEnd shape endName ts[endName-1]!)).getD endName
      let (word,stop) := if endArgs > endName && ts[endArgs]?.any (·.text == ".") &&
          endArgs+1 < ts.size then
        let (suffix,_,stop) := selectorAt ts (endArgs+1)
        (word ++ "." ++ suffix,stop)
        else (word,endArgs)
      let uses := fun last =>
        if endName == endArgs then ts.any inserted i last else
          ts.any inserted i endName || ts.any inserted endArgs last
      let last := if label?.isSome && ts[stop]?.any (·.text == ".") then stop+2 else stop
      let called := ts[stop]?.any (·.text == "(")
      let typed := called || Frame.RowBinding.inType {} shape i
      let observed := stop >= i+3 || typed
      if (!observed && !(track && word.contains '{')) || !uses last then continue
      if track then
        let roles := ts.foldl supplies {} i last
        if !roles.isEmpty then needed := needed.push roles
      unless observed do continue
      if (word.contains '{' || label?.any (·.contains '{')) && deferred.get.contains ts[i]!.line then continue
      if label?.isSome then
        let terms := ts.extract i last
        let terms := if indexedAt ts i stop then
          let j := Frame.Logical.Calls.through ts.size (fun n => ts[n]!.text == ")") stop
          terms.push ts[j]!
          else terms
        let (values,fields) := openSelections b f.definitionId {} (.pure {}) terms (.initializer sites #[] captured) (joint := true)
        direct := values ++ direct
        columnTypes := fields ++ columnTypes
      else
        let target? := match Identifier.qualified word with
          | some (name,prop) =>
            let property? := numericProperty? prop called false
            if typed then some (if property? == some true then name else word)
            -- A live place can shadow a layout with the same name.
            else if Identifier.privateName ts[i]!.text then none
            else if (EncodingPart.ofName? prop).isSome && name.contains '.' then
              -- Representation selectors follow the numeric endpoint.
              let members := (name.splitOn ".").reverse
              let parts := members.dropWhile fun n => (EncodingPart.ofName? n).isSome
              match parts with
              | field :: head :: rest =>
                let endField := stop - 2 * (1 + members.length - parts.length)
                -- `.bits` can select a raw endpoint. A later `.low`
                -- selects the value, so supplying it alone keeps the type private.
                let raw := ts[endField+1]?.any (fun (t : Token) => t.text == "bits") &&
                  (NumericMember.named? field).any (fun (member : NumericMember) => member matches .lower | .upper | .infinity | .nan)
                if (numericProperty? field false false).isSome &&
                    uses (if raw then endField+2 else endField)
                  then some (String.intercalate "." (head::rest).reverse) else none
              | _ => none
            else property?.map fun _ => name
          | none => if typed then some word else none
        let some owner := target? | continue
        -- An open syntax name belongs to the caller. A computed static name
        -- carries the supplier that captured it, even without a fixed prefix.
        if owner.front == '{' then
          unless captured (Frame.Family.unbraced (leadingName owner)) do continue
        -- A complete type input already records the selected column.
        -- Its issued layout can be empty on a closed alternative.
        else if path.selected && owner.contains '{' && f.parameters.any (fun p =>
            !p.input.captured && u.bindings[p.key]? == some owner) then continue
        -- A single name with no supplied suffix has already been
        -- resolved in the scope of its column, place or default.
        if !owner.contains '{' && !ts.any inserted (i+1) stop then
          let first := ts[i]!
          if let some row := sites[first.sourceLine-1]? then
            let source := row.token first.sourceColumn
            if let .bound name _ _ := source then
              if let some link := input? links name then
                if !link.argument && link.text == owner then continue
            else if !typed && first.sourceLine ≤ call.headers.size &&
                !(row.inputOffsets source first.sourceColumn first.width).any (fun k =>
                  row.token (first.sourceColumn+k) matches .bound ..) then continue
        let scope := suppliedOrigin file sites ts[i]!
        for name in (choices owner (fun _ => (b.names scope.1).nominals.keys.toArray)).qsort (· < ·) do
          let some key := (b.providers scope.1).nominal? name | continue
          -- A written property keeps its receiver on the typed row.
          -- Replay split suffixes and whole supplied selectors here.
          if path.closed && path.multiple && !offered && !typed && owner == name &&
              !ts.any inserted (i+1) stop then rowProperty := true
          else layouts := (scope.1,({key,selector? := some name} : TypeSelection)) :: layouts
    return (({direct,columnTypes,rowProperty,layouts := layouts.reverse.eraseDups} : OperandSelections),needed)
  let forwarded? := guarded?.bind fun _ => path.call?.get
  let selected := (path.guarded?.getD path.call?).get.elim empty (project mixed forwarded? false)
  let some alt := path.marked?.bind (·.get) | return selected.1
  let alt? := if guarded?.isNone && !path.selected then some alt else do
    let start := CallPath.start path.root b.subject (.pure alt.prepared.families.definitions)
    path.issueFrom (← start.marked?.bind (·.get))
  let some alt := alt? | return selected.1
  let extra := project mixed none false alt
  let combine := fun (a b : OperandSelections) =>
    {a with rowProperty := a.rowProperty || b.rowProperty,layouts := (a.layouts ++ b.layouts).eraseDups,
            direct := a.direct ++ b.direct,columnTypes := a.columnTypes ++ b.columnTypes}
  let both := combine selected.1 extra.1
  -- A caller's protected column can supply a shadowed guard and its
  -- operand together, even if the ordinary assignment disables the arm.
  let shadow := if guardedColumn then bound alt.headers else []
  let offers := fun (key : String) =>
    let name := Frame.Family.roleKey key
    if shadow.contains name then ["{`" ++ name ++ "`}"] else []
  let both := if shadow.isEmpty then both else
    (path.roleCalls (fun _ => []) offers).foldl (init := both)
      (fun result node => combine result (project false none true node).1)
  unless mixed do return both
  return partialAssignments path alt (selected.2 ++ extra.2) both fun acc node =>
    combine acc (project false none false node).1

private def expansion (f : Frame.DeclarationFamily) (b : Review)
    (args : List Operand) (supplied : Captured) (links : Links) (outer? : Option Projection)
    (selectors? : Option Scopes) (plan? : Option ControlPlan)
    (enclosing : Captured) (reached : Reads) (fieldOnly initializerOnly earlier : Bool)
    (bodies : BodyReads) : Report × BodyReads := Id.run do
  let scope := b.inputs?.getD {}
  -- A type sees the whole invocation. A default sees only earlier arguments.
  let render := renderOperand f supplied (if b.callPath?.any (!·.closed) then none else b.initializerChoices?)
  let applied := Thunk.mk fun _ => Id.run do
    let mut env := literals enclosing
    let mut defaults := #[]
    for (p,i) in args.zipIdx do
      if omitted p then
        let text := render p.text env
        -- A signature's shape already follows the generated header.
        if p.input.captured || (scope.before f.definitionId p.text).isNone then
          defaults := defaults.push (i,p,text)
        unless p.input.captured do env := env.insert p.key text
      else if !p.input.captured then
        if let some a := supplied[p.key]?.join then env := env.insert p.key a.text
    return (env,defaults)
  let known := Thunk.mk fun _ => fixedInputs f b supplied true enclosing outer?.isSome
  let spell := fun ty => if literalName f ty then ty else
    render (codeValues b f.definitionId known ty) applied.get.1
  let constrained := args.any fun p => omitted p || constrains (some links) p
  -- The issued fields already include the layouts selected by syntax
  -- copies. Keep the requirements on supplied places.
  let uses := if !constrained then {} else
    usedInputs (if fieldOnly then args.filter (fun p => !omitted p) else args) (some links)
  let types := Thunk.mk fun _ => inputBindings f b supplied (.pure links) known true
  let view := {b with supplied := links,plan?}
  let issued := Core.deferredIndex fun _ => syntaxOperands f view known supplied
  let annotate := annotationTypes f view types issued true
  -- The column reader follows individual cells of a list. Review
  -- a supplied word or expression here when the body consumes it.
  let bodyInputs := args.filter fun p => !omitted p &&
    ((p.input matches .capture .constant) || (p.input matches .text) &&
      links[p.key]!.text.front != '[' && (earlier || p.supplied?.isSome || !links[p.key]!.reads.isEmpty))
  let reads? := selectors?.map (·.guards)
  let reads? := if bodyInputs.isEmpty then reads? else
    let inputs := (placeholders f).get
    let keys := staticKeys inputs
    -- A private spelling can hide the other spelling of an input.
    -- Use the binder's own lifetimes when the two overlap.
    let hidden := f.locals.keys.foldl (init := ({} : Frame.Substitution.Bindings)) fun m k =>
      if !inputs.contains k && (Frame.DeclarationFamily.supplied? (fun a => inputs[a]?) (Frame.Family.roleKey k)).isSome
      then m.insert k "" else m
    -- A statement-only arm need not emit a public guard report.
    -- Its test still decides which rows can consume the input.
    let groups := selectors?.getD {}
    let closed := b.callPath?.any (·.closed)
    let arms := f.body.any fun row =>
      let op := Frame.FamilyDirective.control? row.toSubstring.trimLeft
      op == some "if" && closed || op.isSome && groups.sites.isEmpty
    let groups := if !arms then groups else
      let fixed := if closed then inputs.insertMany (literals known.get).toList else inputs
      (scopedSelectors f b known.get (.pure fixed) outer? (links? := some (.pure links))).get
    let used := if hidden.isEmpty && groups.sites.isEmpty then f.body.foldl (mentions keys) {} else Id.run do
      let margins := workerMargins f groups
      let mut used := {}
      for row in f.body, i in [:f.body.size] do
        if groups.sites[i]?.any (fun g => margins[g]!.isNone) then continue
        let visible := if hidden.isEmpty then keys else keys.insertMany (f.locals.visible i hidden).toList
        used := mentions visible used row
      return used
    let bound := Thunk.mk fun _ => b.callPath?.bind fun path =>
      path.call?.get.filter fun call =>
        call.inputHeaders?.isSome || call.headers.any (fun row => Vive.Text.hasPair row.text ':')
    let names := bodyInputs.filterMap fun p =>
      let key := Frame.Family.unbraced p.key
      if !used.contains key then none else
      let linked := fun (call : Invocation) =>
        !(p.input matches .text) || call.use.keys[p.key]?.any (fun k => !k.marks.isEmpty)
      let priced := !links[p.key]!.reads.isEmpty || bound.get.any linked
      if priced then some key else none
    if names.isEmpty then reads? else some ((reads?.getD {}).insertMany names)
  let guardReads := fun (p : Operand) =>
    let key := Frame.Family.unbraced p.key
    !omitted p && (selectors?.any (fun g => g.guards.contains key) ||
      !links[p.key]!.reads.isEmpty && reads?.any (·.contains key))
  let columns := Thunk.mk fun _ =>
    let inputs := (placeholders f).get
    let fixed := if b.callPath?.any (·.closed) then inputs.insertMany (literals known.get).toList else inputs
    (scopedSelectors f b known.get (.pure fixed) outer? (links? := some (.pure links))).get
  let positions := args.toArray
  let mut lists : Std.HashMap String PricedList := {}
  for p in positions do
    if !omitted p then
      if let some read := columnPrices reached.tuples b f columns (selectors?.elim [] (·.calls)) p links[p.key]! then
        lists := lists.insert p.key read
  let mut inputs := positions.map fun p =>
    let forwarded := if plan?.isSome || p.supplied?.isSome && !omitted p then some p.key else none
    let fields := match p.input with
      | .capture (.value (some ty)) =>
        let value := spell ty.val
        -- Two suppliers can use the same spelling for different types.
        let names := (annotate ty.val).map (b.display ∘ TypeSelection.key)
        let refs? := if names.isEmpty || names == [value] then none else some names
        let annotation? := if value == ty.val then none else some ty.val
        templateInput p.input id (some value) ++ Json.opt "annotation" annotation? ++ Json.opt "references" refs?
      | _ => templateInput p.input id
    let item := Json.mkObj <| fields ++ Json.opt "name" forwarded
    let item := lists[p.key]?.elim item fun list =>
      if list.prices.isEmpty then item else
      (item.setObjVal! "rows" (toJson list.selected)).setObjVal! "constants" (Json.mkObj list.prices)
    let guarded := guardReads p
    let priced := lists[p.key]?.any (!·.prices.isEmpty)
    if !(guarded && !priced || uses.contains p.key) then item else
      let a := links[p.key]!
      let shown := !guarded && a.reads.isEmpty && (forwarded == some a.text ||
        !p.input.captured && !a.argument && (supplied[p.key]?.join).any (·.text == a.text))
      if shown then item else
      let item := reportOperand item "argument" (if p.input.captured then a.text else p.text) a.text
      if a.reads.isEmpty || lists.contains p.key then item else item.setObjVal! "constants" (Json.mkObj a.reads)
  let report := fun (inputs : Array Json) => Json.mkObj <| [("inputs",.arr inputs)] ++ Json.opt "control" (plan?.map (·.steps))
  let (received,remote) := reached.rowInputs.partition (·.traversal?.any (·.site == f.definitionId))
  -- Keep each imported spelling even when two of them select one layout.
  -- One projection covers all rows at this call. Only closed invocations
  -- share it beyond the lexical call site.
  let shared := b.pending.isEmpty && b.callPath?.any (fun p => p.selected && p.multiple)
  let operands : OperandSelections :=
    if shared && bodies.operands then {} else insertedSelections f view links
  let bodies := if shared && (operands.rowProperty ||
      !(operands.layouts.isEmpty && operands.direct.isEmpty && operands.columnTypes.isEmpty))
    then {bodies with operands := true} else bodies
  let names := operands.layouts.map Prod.snd
  let added : CatalogReads :=
    {direct := operands.direct,columnTypes := operands.columnTypes,layouts := names}
  let punctuation := Thunk.mk fun _ => syntaxKeys f
  if selectors?.isNone && !constrained && outer?.isNone && received.isEmpty &&
      plan?.all (·.reads.isEmpty) && !f.body.any (hasSelector f (selectorPrice (.pure links)) (indexedInputs b f known) known) &&
      !f.body.any (readsType issued) && !links.values.any (·.expression?.isSome) &&
      !f.body.any (fun text => !(statementTargets f b punctuation text).isEmpty) then
    let row := added.report (report inputs) b.display
    return ({row,rowInputs := remote,required? := reads?,layouts := names},bodies)
  let body? : Option Reads := selectors?.map (fun scopes => {scopes := scopes}) <|>
    outer?.map fun _ => memberBody f view known.get outer?
  let owners := Core.deferredIndex fun _ =>
    let (route,r) := (defaultOperands view f supplied known.get (.pure links)).run {tuples := reached.tuples}
    (route,r.tuples)
  let (catalog,bodies) := templateConstants f view known supplied
    (fun i => positions[i]?.any omitted) body? outer? enclosing issued owners bodies
    (fun scopes line loops => reachedRows? view f scopes line loops true)
  let required? := if !f.assembly && constrained then some ((reads?.getD {}).insertMany
    (uses.toList.map Frame.Family.unbraced)) else reads?
  let passed := args.flatMap fun p =>
    if !(uses.contains p.key || guardReads p) then [] else
    let link := links[p.key]!
    -- A list consumed only by a selector contributes its active fields
    -- through the expansions. Its other cells cannot supply a byte path.
    let projected := fun (g : Scopes) =>
      let columns := g.groups.filter fun row => Frame.Family.roleKey row.dependency == Frame.Family.roleKey p.key
      !columns.isEmpty && columns.all (·.rows?.isSome)
    if !p.input.captured && !uses.contains p.key && link.text.front == '[' && selectors?.any projected then
      link.layouts.filter (fun r => !b.headers.get.calls.byteLayouts.contains r.key) else
    if !initializerOnly || p.input.captured || link.layouts.isEmpty then link.layouts else
    -- A closed initializer owns the layout of a supplied type, even
    -- when that argument expands to an application or qualified name.
    let selected := b.initializerChoices?.any fun choices =>
      let names := choices.get.types
      (names[p.key]? <|> names[marker p.key]?).any fun values =>
        values.all fun a => !(nominalMatches b.providers a).isEmpty
    if Identifier.valid (Frame.Family.roleKey link.text) true || selected then [] else link.layouts
  let layouts := passed ++ catalog.layouts
  -- The token stream preserves the order of imported spellings from all
  -- suppliers. Replace overlapping projections with that one sequence.
  let layouts := if names.isEmpty then layouts else
    let selected := Std.HashSet.ofList (names ++ plainLayouts (names.map TypeSelection.key))
    layouts.filter (!selected.contains ·) ++ names
  let catalog := {catalog with
    layouts,
    columnTypes := supplementColumns catalog.columnTypes added.columnTypes,
    direct := catalog.direct ++ added.direct}
  let mut defaults := #[]
  if args.any omitted then
    for (i,p,text) in applied.get.2 do
      defaults := defaults.push (i,p.text)
      if text != p.text then inputs := inputs.modify i (·.setObjVal! "default" (.str text))
      -- Preserve each default's supplier when two reached layouts share a spelling.
      if !p.input.captured && !(catalog.layouts.isEmpty && reached.layouts.isEmpty && reached.types.isEmpty) then
        let used := fun k => catalog.layouts.any (·.key == k) || reached.layouts.any (·.key == k) ||
          reached.types.any (·.get.any (·.key == k))
        let selected := (issued.get.getD p.key []).flatMap (suppliedTypes b)
        let refs := selected.filterMap fun ref => if used ref.key then some (b.display ref.key) else none
        unless refs.isEmpty || refs == [text] do inputs := inputs.modify i (·.setObjVal! "references" (toJson refs))
  let row := report inputs
  let row := if defaults.isEmpty then row else row.setObjVal! "defaults" (toJson defaults)
  let row := body?.elim row fun r =>
    let scopes := r.scopes
    let groups := if lists.isEmpty then scopes.groups else scopes.groups.map fun g =>
      let rows? := lists.values.findSome? (fun entry => entry.rows[g.site]?)
      if g.rows?.isNone || rows?.isNone then g else {g with rows?}
    let r := {r with scopes := {scopes with groups}}
    (r.toGenerated.report row f {}).1
  -- A helper may iterate over a whole indexed expression from its caller.
  let rowInputs := catalog.columnTypes.filterMap fun r => do
    let src ← r.traversal?
    guard (src.site != f.definitionId)
    return {r with name := src.table ++ ".rows"}
  -- A bare operand forwards the caller's occurrence. A written hole
  -- also exposes a local choice, even when a nested input supplies it.
  let local_ := if rowInputs.isEmpty then catalog.columnTypes else
    catalog.columnTypes.filter (·.traversal?.all fun t => t.site == f.definitionId || t.marked)
  let catalog := {catalog with columnTypes := received ++ local_}
  return (⟨catalog.report row b.display,none,constants catalog.cells,required?,catalog.layouts,rowInputs ++ remote⟩,bodies)

/-- Restore a protected root before looking up an input or applying rows. -/
private def selectorName (t : Token) :=
  match t.role with
  | .spelling root => root ++ t.text.drop (Source.labelName root).length
  | _ => t.text

private def fixedSelection (owner : Frame.DeclarationFamily) (args : Captured)
    (name : String) : Option Fixed := do
  let root := leadingName name
  let selected? := suppliedPath? args root name
  if selected?.isNone || owner.parameters.any (fun p => p.input.captured && p.key == root) then
    return {site := owner.definitionId,text := Source.labelPath name}
  let arg ← selected?.join
  return {arg with text := Source.labelPath arg.text}

/-- An ordinary statement must bind a worker or forward a role to
    another fragment before a header can read the file's settings. -/
private def reviewedSettings (f : Frame.DeclarationFamily) : Frame.RoleDirectives :=
  if f.roles.isEmpty || !f.statements || !f.locals.workers.isEmpty || f.locals.selected?.isSome ||
      f.parameters.any (fun p => p.input matches .text) ||
      f.body.any (fun s => s.contains ':' || Frame.FamilyDirective.invokes s.toSubstring) then f.roles else #[]

/-- A forwarded syntax operand can supply a field opening or a default. -/
private def Fixed.workerTerms? (role : Fixed) : Option (Array Token) := do
  guard (role.text.any fun c => c matches '.' | '(' | '[' | '=' | ':')
  let ts := Frame.rowTemplate (codeTokens role.site role.text)
  guard (ts[1]?.any fun t => Frame.Logical.startsSelector t || (t.text matches "=" | ":"))
  return ts

/-- Read omitted separators with the supplied opening in place. Keep the
    input as its root so that row selection still finds the original issuer. -/
private def workerInputs (ts : Array Token) (known : Thunk Captured) : List String := Id.run do
  let mut first := 0
  let mut out := #[]
  for i in [2:ts.size-2] do
    let t := ts[i]!
    if t.text == "=>" then break
    unless Frame.Logical.startsSelector ts[i+1]! ||
        Frame.Logical.Direct.startsGroup {closed := true} t ts[i+1]! ts[i+2]! true do continue
    let some a := argument? known.get (selectorName t) | continue
    -- The borrow closes this group even when its name arrives separately.
    if a.text.front == '&' then
      out := (out ++ ts.extract first i).push {t with text := "&"}
      if a.text != "&" then out := out.push t
      first := i+1
      continue
    let some parts := a.workerTerms? | continue
    out := out ++ ts.extract first (i+1)
    for part in parts.extract 1 (parts.size-1) do
      out := out.push {t with text := part.text}
    first := i+1
  let words := if first == 0 then ts else out ++ ts.extract first ts.size
  return (Frame.Logical.workerDefaults words 2).map selectorName

private def saveRole (b : Review) (role : Fixed)
    (selected : String → Bool := fun _ => true) : StateM Reads Unit := do
  let name := renderedPattern (Source.labelName role.text)
  let some entry := b.roles.get[role.site]? | return
  let .ok source := entry.get | return
  let unknown := !source.named.contains name
  let open_ := name.contains '{'
  if unknown && !open_ && source.defaultType.isNone then return
  let possible := choices name fun _ => source.named.keys.toArray
  let saved := (← get).workerRoles.getD role.site {}
  let named := possible.foldl (init := saved.named) fun acc n =>
    if selected n then (source.named[n]?).elim acc (acc.insert n) else acc
  let fallback := (open_ || (unknown && Identifier.valid name true)) && selected name
  let defaultType := if fallback then source.defaultType else saved.defaultType
  unless named.isEmpty && defaultType.isNone do
    let value := {source with named,defaultType}
    modify fun r => {r with workerRoles := r.workerRoles.insert role.site value}

/-- An issued name can still have an ambient hole. Assign each
    matching role to the module that supplies it at execution. -/
private def recordRole (b : Review) (role : Fixed) (receiver? : Option Origin := none) : StateM Reads Unit := do
  let mut role := if role.text.front == '&' then {role with text := (role.text.drop 1).trimLeft} else role
  if let some ts := role.workerTerms? then
    let root := ts[0]!
    unless (Frame.Logical.workerDefaults ts 0).any (·.text == root.text) do return
    role := {role with text := selectorName root}
  let some receiver := receiver?.filter (· != role.site) | return ← saveRole b role
  let get? := fun k => b.roles.get[k]?.map fun r => r.get.map (·.toHeaderRoles)
  let supplier := fun k =>
    ((Frame.Logical.roleSupplier? k role.site receiver? get?).toOption.join).elim role.site Prod.fst
  if role.text.contains '{' then
    saveRole b role
    saveRole b {role with site := receiver} (fun k => supplier k == receiver)
  else
    saveRole b {role with site := supplier role.text}

/-- Carry a newly filled part with its list when another row can shadow it. -/
private def retainParts (slots : Captured) (links : Links) (owners : Array OperandScope)
    : Links × Array OperandScope := Id.run do
  let mut out := links
  let mut updated := owners
  for (key,link) in links do
    let some (i,text) := link.tuple? | continue
    if text.front != '[' || !text.contains '{' then continue
    let some owner := owners[i]? | continue
    let parts := slots.toList.filter fun (k,v) => v.any (·.literal) && owner.acquires text k
    if parts.isEmpty then continue
    out := out.insert key {link with tuple? := some (updated.size,text)}
    updated := updated.push {owner with early := owner.early.insertMany parts}
  return (out,updated)

private def operandAliases (fields : List String) (inputs : Thunk Keys) : Keys :=
  let keys := Std.HashMap.ofList (fields.map fun k => (k,k))
  fields.foldl (init := keys) fun names k =>
    let raw := Frame.Family.unbraced k
    let quoted := "`" ++ raw ++ "`"
    let plain := Frame.Family.roleKey k
    let slot := marker plain
    -- An explicit hole selects its marked column before a protected peer.
    let names := if k.front == '{' && raw.front == '`' && !keys.contains plain &&
        !keys.contains slot && !inputs.get.contains k && (input? inputs.get slot).isNone then names.insert slot k else names
    let names := if k.front == '{' && !keys.contains quoted && inputs.get.contains quoted then
      names.insert quoted k else names
    let name := if k.front == '{' then raw else quoted
    if keys.contains name then names else
    let selected := if k == plain && keys.contains slot && !inputs.get.contains slot then slot else
      if keys.contains plain then plain else k
    names.insert name selected

/-- With a separately marked quote, a whole worker operand can select
    the bare column while the same component in a name follows the hole. -/
private def bareWorkerPeer? (inputs : Thunk Keys) (aliases : Keys) (raw : String) : Option String := do
  guard (raw.front == '`' && inputs.get.contains (marker raw))
  let bare := Source.memberName raw
  guard (aliases[raw]? == some (marker bare))
  return bare

/-- A simple cell with no binding or declaration cannot supply a separate role. -/
private def mayNameRole (lexical : Source.FileExports) (roles : Frame.PlaceTypes) (known : Captured) (item : String) :=
  roles.defaultType.isSome || roles.named.contains item || lexical.procedures.contains item ||
    lexical.nominals.contains item || lexical.codes.contains item || lexical.tables.contains item ||
    known.contains item || !Identifier.valid item

/-- A row can supply the name inside an operand, heading or list.
    When the selected helper also comes from the row, keep its selector. -/
private def captureColumns (sites : Thunk ColumnSites) (inputs : Thunk Keys) (line : Nat) (home : Origin)
    (target : NestedUse) (loops : List Frame.Family) (b : Review) (known : Captured)
    (choices : Array ColumnPath) : List String × Bool := Id.run do
  if loops.isEmpty then return ([],false)
  let foreign := Core.deferredIndex fun _ => sites.get.inputs.values.any (fun v => v.any (fun a => a.site.1 != home.1))
  let terms := target.operands.filterMap fun p =>
    if !omitted p && !p.input.captured then some (operandText p) else
    let typed := !omitted p && (p.input matches .capture (.value _))
    if !typed && !foreign.get then none else
    let text := operandText p
    if typed && text.contains '{' || foreign.get && Vive.Text.hasPair text ':' then some text else none
  if terms.isEmpty then return ([],false)
  let fields := (loops.flatMap (·.names.toList)).eraseDups
  -- A local scalar column projects directly into an explicit value
  -- when no syntax argument or other spelling can claim that cell.
  if let [loop] := loops then
    if let [field] := fields then
      if !foreign.get && b.callPath?.any (·.closed) && target.operands.all (·.input.captured) then
        let names := Std.HashSet.ofList (inputs.get.keys.map Frame.Family.roleKey)
        if Identifier.valid field && !names.contains field && !loop.rows.isEmpty &&
            terms.all (fun t => !t.contains '`' && holeNames t == #[field]) &&
            loop.rows.all (fun row => row.all fun cell =>
              Identifier.valid cell && cell != field && !names.contains cell) then return ([],false)
  let keys := operandAliases fields inputs
  let headings := terms.filterMap fun t => do
    let head ← (argument? known t).bind (·.worker?)
    guard (head.site == home)
    return head.text
  let refs := terms.foldl (init := {}) fun refs term =>
    let refs := mentions keys refs term
    (bareWorkerPeer? inputs keys term).elim refs (refs.insert ·)
  let used := headings.foldl (mentions keys) refs
  if used.isEmpty then return ([],false)
  let used := target.row?.elim used fun pair => mentions keys used pair.1
  -- A name in a supplied list can match another column in this scope.
  let used := if !terms.any (·.front == '[') then used else
    choices.foldl (init := used) fun names path => path.foldl (init := names) fun names m =>
      if m.operand.front != '{' && known.contains m.column then
        names.insert m.column else names
  let fields := fields.filter used.contains
  if !headings.isEmpty || terms.any (fun t => (workerText? known t).isSome) then return (fields,true)
  unless (sites.get.projections line fields).isEmpty do return (fields,true)
  if fields.any (fun k => (sites.get.source? line k).any fun (_,_,s) =>
      s.home != home || !s.varying.isEmpty) then return (fields,true)
  let lexical := b.names home.1
  if b.roles.get.isEmpty && lexical.procedures.isEmpty && lexical.codes.isEmpty &&
     lexical.tables.isEmpty && lexical.nominals.isEmpty then return ([],false)
  if let [loop] := loops then
    if loop.argument?.isNone && !loop.rows.isEmpty &&
        terms.all (fun t => t.front == '{' && (input? keys t).isSome) then
      let roles := ((b.roles.get[home]?).bind (·.get.toOption)).getD {}
      unless loop.rows.any (·.any (mayNameRole lexical roles sites.get.inputs)) do return ([],false)
  let aliases := keys.filter (· != ·)
  let marked := target.operands.any (fun p => !omitted p && !p.input.captured && p.key.front == '{')
  if !marked && !terms.any (fun t => !(mentions aliases {} t).isEmpty) then
    let some roles := (b.roles.get[home]?).bind (·.get.toOption) | return ([],false)
    unless terms.any (fun t => keys.contains t &&
      (roles.defaultType.isSome || roles.named.contains (Source.labelName t))) do return ([],false)
  -- A bare syntax argument can carry a separate worker role without
  -- replacing its lexical use as a type or catalog.
  return (fields,terms.any fun t => t.front == '[' || t.contains '(')

/-- Keep a heading's written names distinct from its interpolations.
    A helper can also unpack or iterate the cells in a supplied list. -/
private def selectedOperands (known bound : Captured) (aliases : Keys) (pairs : ColumnPath)
    (written supplied : List Operand) : List Operand :=
  let marks := markers bound
  written.zipWith (fun p q =>
    if omitted p then q else
    let raw := operandText p
    -- Rewriting a quoted field component as a braced hole can select
    -- a distinct column. Let the field reader use the written role.
    if raw.contains '.' && raw.contains '`' && raw != operandText q &&
        (guardOperands (p.begin_.path,1) raw 0).any (fun term => (memberField? known term).isSome)
      then {q with text := raw} else
    if p.input.captured && !Vive.Text.hasPair raw ':' &&
        !((p.input matches .capture (.value _)) && raw.contains '{') then q else
    -- Issuing a cell by its column key preserves the supplier. Explicit
    -- holes alongside plain or quoted names keep their original bindings.
    if raw.front == '[' then
      let cells := pairs.foldl (init := ({} : Keys)) fun names m =>
        if m.operand.front == '{' || !known.contains m.column || !bound.contains m.column ||
            pairs.any (fun other => other.operand == m.column && other.column != m.column) then names else
        let names := names.insert m.operand m.column
        -- A marked quote beside its private plain peer can supply
        -- both spellings of the caller's chosen column.
        let name := Frame.Family.unbraced m.column
        let bare := Source.memberName name
        if m.column.front == '{' && name.front == '`' && bound.contains (marker bare) &&
            !known.contains (marker bare) && (m.operand == bare || m.operand == name) then
          (names.insert bare m.column).insert name m.column else names
      let cells := if cells.isEmpty then cells else (holeNames raw).foldl (fun keys key =>
        let slot := marker key
        keys.insert slot slot) cells
      {q with text := substitute raw cells} else
    let alias? := aliases[raw]?
    if alias?.any (·.front == '{') || (workerText? known raw).isSome then
      {q with text := if raw.front == '{' then alias?.getD raw else raw} else
    -- Keep the braces around each supplied component. The leading
    -- component determines which file supplies the assembled name.
    if (mentions marks {} raw).isEmpty then q else {q with text := raw}) supplied

private def selectedRole? (home : Origin) (inputs : Thunk Keys) (known bound : Captured) (written : List Operand)
    (aliases : Keys) (pairs : ColumnPath) (issued : Captured) (p : Operand) : Option RoleSource := do
  let slot ← written.find? (·.key == p.key)
  let raw := Source.Targets.name (operandText slot)
  guard (raw.front != '{' && !p.input.captured && !omitted p)
  let matched? := pairs.find? fun m =>
    m.operand == raw && m.depth?.isSome &&
      (p.key.front != '{' || m.column != marker raw || known.contains m.column)
  let field ← matched?.map (·.column) <|>
    (bareWorkerPeer? inputs aliases raw).filter bound.contains <|> aliases[raw]?
  guard (field.front != '{' || raw == operandText slot)
  -- An exact selection already issued its own value. Looking up the
  -- column again by name could reach a later binding.
  let a ← (matched?.bind fun _ => issued[raw]?.join) <|> bound[field]?.join
  let literal := (home,Source.memberName raw)
  let selected := (a.site,a.text)
  let chosen :=
    if field == raw || matched?.isSome then selected
    else if inputs.get.contains raw then
      (argument? known raw).elim literal fun a => (a.site,a.text)
    else if field.front == '{' || inputs.get.contains field then literal
    else selected
  return {literal,chosen,alias := field != raw}

/-- Index by the whole selection once per group. Equal words in separate
    rows can have different suppliers. Keep the fields of each row together. -/
private def ColumnSites.forward (sites : ColumnSites) (line : Nat)
    (names : List String) : List (Keys → List Suppliers) := Id.run do
  let projected := sites.projections line names
  unless projected.isEmpty do
    let mut table : Std.HashMap (List String) (List Suppliers) := {}
    for row in sites.project projected names do
      let key := row.map Prod.fst
      let path := names.zip (row.map Prod.snd)
      let paths := table.getD key []
      unless paths.contains path do table := table.insert key (path :: paths)
    return [fun env => (table.getD (names.map (substitute · env)) [[]]).reverse]
  let mut groups : Std.HashMap Nat (Frame.Family × List (String × CellSource)) := {}
  for key in names do
    if let some (group,loop,source) := sites.source? line key then
      groups := groups.insert group (loop,(key,source) :: (groups[group]?).elim [] Prod.snd)
  let mut readers : List (Keys → List Suppliers) := []
  for (group,loop,fields) in groups do
    let key := sites.rows.groups[group]!.dependency
    let list? := (argument? sites.inputs key).filter (·.text.front == '[')
    let fixed? := list?.map (fun a => !a.text.contains '{')
    let cell := fun (home : Origin) => ({home,literal := fixed?.getD (home != sites.home)} : CellOrigin)
    let homes := fun (i : Nat) => fields.map fun (k,s) => (k,cell (s.varying[i]?.getD s.home))
    let defaults := [fields.map fun (k,s) => (k,cell s.home)]
    if fields.all (·.2.varying.isEmpty) then
      readers := (fun _ => defaults) :: readers
    else
      let words := fun (env : Keys) => fields.map fun (k,_) => substitute k env
      let mut table : Std.HashMap (List String) (List Suppliers) := {}
      for row in loop.rows, i in [:loop.rows.size] do
        let key := words (Frame.Substitution.environment loop.names row)
        let path := homes i
        let paths := table.getD key []
        unless paths.contains path do table := table.insert key (path :: paths)
      readers := (fun env => (table.getD (words env) defaults).reverse) :: readers
  return readers

/-- Read an issued operand in the row where it was selected. Its
    spelling and supplier can both differ from the current column. -/
private def ColumnSites.forwardSelections (sites : ColumnSites) (line : Nat)
    (selections : ColumnPath) : List (Keys → List Suppliers) := Id.run do
  let mut offset := line
  let mut pending := selections
  let mut readers := []
  for _ in [:sites.rows.sites[line]?.getD 0] do
    if pending.isEmpty then break
    let some scope := sites.rows.at? offset | break
    let (here,outer) := pending.partition (fun m => m.depth? == some (scope.loops.length - 1))
    pending := outer
    unless here.isEmpty do
      for query in sites.forward offset (here.map (·.column)) do
        let read := fun (env : Keys) =>
          let cells := here.foldl (init := env) fun acc m => acc.insert m.column (env.getD m.operand m.operand)
          (query cells).map fun homes => here.filterMap fun m =>
            (homes.find? (·.1 == m.column)).map fun p => (m.operand,p.2)
        readers := read :: readers
    offset := scope.site
  return readers

/-- A protected use can name a bare column unless it has its own binder. -/
private def offeredKey (loops : List Frame.Family) (key : String) :=
  if key.front != '`' || loops.any (·.names.contains key) then key else
  let bare := Source.memberName key
  if loops.any (·.names.contains bare) then bare else key

/-- A whole identifier selects a cell directly in a fixed row. -/
private def columnRoles? (b : Review) (home : Origin) (known : Thunk Captured)
    (loops : List Frame.Family) (key : String) (origins : CellSites) : Option (Array String) := do
  let [loop] := loops | none
  guard (loop.argument?.isNone && !loop.rows.isEmpty && key != "_" && Identifier.valid key)
  let i ← loop.names.findIdx? (· == key)
  let site := origins.defaults.headD home
  let lexical := b.names site.1
  let roles := ((b.roles.get[site]?).bind (·.get.toOption)).getD {}
  let available := mayNameRole lexical roles known.get
  let mut seen : Std.HashSet String := {}
  let mut selected := #[]
  for row in loop.rows do
    let item := row[i]?.getD key
    if origins.cells.isEmpty && !available item then continue
    let (found,next) := seen.containsThenInsert item
    seen := next
    unless found do selected := selected.push item
  return selected

private def RoleSource.role (s : RoleSource) : Fixed :=
  {site := s.chosen.1,text := s.chosen.2}

private def computedOffer (name : String) :=
  name.back == '}' && name.contains '('

/-- A selected role belongs to the cell that supplied its name, even
    when a caller chooses the worker that eventually reads it. -/
private def selectedRoles (b : Review) (home : Origin) (known : Thunk Captured) (loops : List Frame.Family)
    (key : String) (origins : CellSites) (init : α) (use : α → Captured → Fixed → StateM Reads α)
    (issued := false) (slots : Thunk (Option ColumnScope) := .pure none) : StateM Reads α := do
  -- A bare cell in [key] keeps its literal name. Only an explicit
  -- hole can select a separately supplied marked column.
  let bare := known.map fun args => args.filter fun _ a => !(a.any (·.workerRole?.isSome))
  let (args,selected) := match columnRoles? b home known loops key origins with
    | some names => (known,names)
    | none =>
      let index? := slots.get
      if index?.isSome || !loops.tail.isEmpty && computedOffer key then
        let (scope,names) := selectedRows bare.get loops index? none [key] (·.headD key)
        (.pure (known.get.insertMany scope.toList),names)
      else loopRows (symbolicColumns bare loops) known loops key
  let mut out := init
  for name in selected do
    let homes := origins.read name
    for site in (if homes.isEmpty then [home] else homes) do
      let picked? := (argument? args.get name).bind (·.workerRole?)
      let role? := picked?.map RoleSource.role
      -- Fold after row selection, while each supplied root still has its issuer.
      let role? := role? <|> if computedOffer name then
        fixedArgument b site args.get true name else catalogName site args.get name
      -- In an issued column an unbound protected cell names a lexical role.
      let role? := role? <|> if issued && Frame.Family.bracedName name then
        some {site,text := Source.memberName (Frame.Family.unbraced name)} else none
      if let some role := role? then out ← use out args.get role
  return out

private def layoutSlot (b : Review) (text : String) := text.contains '{' && text.contains '.' && b.hasTypes.get

/-- Index selectors once per scope. Nested bare and protected columns
    stay distinct, and each bare default follows its nearest rebound input. -/
private def selectorSlots (f : Frame.DeclarationFamily) (args : Thunk Captured)
    (links : Thunk Links) (rows : Thunk Scopes) : Thunk (Nat → Option ColumnScope) :=
  let slots := Core.deferredIndex fun _ => rows.get.groups.map fun g => Core.deferredIndex fun _ =>
    if g.loops.isEmpty then none else
    pairedSlots g.loops (statementRows f args.get g.loops) (followedColumns links g.loops) []
  rows.map fun scope i => scope.sites[i]?.bind fun k => slots.get[k]?.bind Thunk.get

/-- Issue rows with the same column headers together, once on demand. -/
private def columnGroups (selectors rows : Thunk Scopes) (lines : Array Nat)
    (issue : List Frame.Family → Array Nat → List Nat → Option α) : Thunk (Nat → Option α) :=
  let groups := Core.deferredIndex fun _ =>
    let scopes := rows.get
    let blocks := lines.foldl (init := ({} : Std.HashMap Nat (List Nat))) fun blocks line =>
      let i := scopes.sites[line]?.getD 0
      blocks.insert i (line :: blocks.getD i [])
    blocks.map fun i block => Core.deferredIndex fun _ => do
      let loops := scopes.groups[i]?.elim [] (·.loops)
      let columns ← Scopes.columnLines? selectors block.head! loops true
      issue loops block.reverse.toArray columns
  rows.map fun scope j => do
    let i := scope.sites[j]?.getD 0
    (← groups.get[i]?).get

private def layoutCalls (b : Review) (selectors rows : Thunk Scopes)
    (lines : Array Nat) : Thunk (Nat → Bool → Option IssuedFields) :=
  let groups := columnGroups selectors rows lines fun loops block columns => do
    let path ← b.callPath?
    let multiple := path.multiple || loops.any (·.rows.size > 1)
    let issue := fun compact => Core.deferredIndex fun _ =>
      issuedFields? b.issuedBooks {path with multiple} block compact columns
    return (issue false,issue true)
  groups.map fun lookup j compact => do
    let (full,alternatives) ← lookup j
    (if compact then alternatives else full).get

/-- A supplied field can select a layout from another file. Keep each
    receiver with its row and leave literal private body fields alone. -/
private def suppliedLayouts (f : Frame.DeclarationFamily) (b : Review) (args : Thunk Captured) (links : Thunk Links)
    (choices : Thunk IssuedFields) (sites : Thunk ColumnSites) (selection : Thunk (Nat → Option ColumnScope))
    (line : Nat) (ambient : List Frame.Family → IssuedFields)
    (nested : Thunk (Nat → Bool → Option IssuedFields)) : List TypeSelection := Id.run do
  let text := f.body[line]!
  let ts := initializerNames text (Frame.rowTemplate (codeTokens f.definitionId text))
  let slots := (List.range ts.size).filter fun i => i > 0 && ts[i-1]!.text == "." && ts[i]!.text.contains '{'
  if slots.isEmpty || !sites.get.active line then return []
  let loops := (sites.get.rows.at? line).elim [] (·.loops)
  let projected? := if loops.isEmpty then none else
    nested.get line (slots.all fun i => Frame.Family.bracedName ts[i]!.text)
  -- A successful empty projection has no live row under its guards.
  if projected?.any (·.isEmpty) then return []
  let choices := if loops.isEmpty then choices else .pure (projected?.getD {})
  let chosen := fun (i : Nat) => choices.get[(f.firstLine+line,ts[i-1]!.column)]?
  let issued := Core.deferredIndex fun _ => ambient loops
  let extras := fun (i : Nat) => do
    guard (slots.contains i)
    let alternatives ← issued.get[(f.firstLine+line,ts[i-1]!.column)]?
    let extra := alternatives.reverse.eraseDups.flatMap fun (site,word) =>
      let text := renderedPattern word
      if text.front == '{' then [] else
        let (value,more) := layoutFields b site (.pure {}) ts[i]! true (some {site,text})
        if text.contains '{' then more else [value]
    guard (!extra.isEmpty)
    return extra
  if loops.isEmpty || slots.all (fun i => (chosen i).isSome) then
    let selected := fun (i : Nat) => do
      guard (slots.contains i)
      if let some names := chosen i then
        return names.reverse.eraseDups.flatMap fun (site,text) =>
          let key := some ({site,text} : Fixed)
          let t := (layoutFields b site args ts[i]! false key).1
          -- A syntax operand can name an enclosing column even if
          -- this explicit hole never mentions the formal's name.
          if !text.contains '{' || text.front == '{' || !text.endsWith ")}" && (holeNames text).isEmpty ||
              !b.callPath?.any (fun p => p.root.parameters.any (!·.input.captured)) then [t] else
          t :: (layoutFields b site (.pure {}) ts[i]! true key).2
      let extra ← extras i
      let (first,more) := layoutFields b f.definitionId args ts[i]! true
      return first :: more ++ extra
    let field := layoutSelectors f b args ts (fun _ => f.definitionId) selected
    return slots.flatMap fun i => field[i]!
  let suppliers := ts.map fun t =>
    if t.text.contains '{' then sites.get.select line (t.text.dropWhile (· != '{')) else {}
  let columns := Thunk.mk fun _ => loops.tail.foldl openColumns args.get
  -- An argument inside a supplied list can vary without replacing the
  -- whole collection. Index its columns before resolving the open names.
  let cells := fun (l : Frame.Family) =>
    if (l.argument?.bind (input? links.get)).any (·.text.front == '[') then
      {l with argument? := none} else l
  let words := ts.map Token.text
  let (known,rows) := match selection.get line with
    | none =>
      loopRows (fun (xs : Array String) env => xs.map (symbolic columns · env)) args (loops.map cells) words
    | some (keys,indexed,names) =>
      let slots := (keys,indexed.map cells,names)
      let (scope,rows) := selectedRows args.get loops (some slots) none words.toList List.toArray
      (Thunk.pure scope,rows)
  -- Index an open name once. Several rows can use the same field
  -- with different offsets or receivers.
  let offered := Core.deferredIndex fun _ => Id.run do
    let mut fields : Std.HashMap (Nat × String) (List Token) := {}
    for i in slots do
      for text in (Std.HashSet.ofArray (rows.map (·[i]!))).toArray do
        unless text.front == '{' do continue
        let name := (catalogName f.definitionId args.get text).elim text (·.text)
        let some names := selectedSlot? f.definitionId args.get loops {} name | continue
        let fields' := names.flatMap fun (a : Fixed) =>
          let (first,more) := layoutFields b a.site known ts[i]! true (some a)
          first :: more
        fields := fields.insert (i,text) fields'
    return fields
  let layouts := rows.toList.flatMap fun row =>
    let tokens := ts.mapIdx fun i t => {t with text := row[i]!}
    let homes := suppliers.mapIdx fun i from_ =>
      let origins := from_.read row[i]!
      if ts[i]!.text.front == '{' || origins.isEmpty then origins else [f.definitionId]
    let home := fun i => homes[i]!.headD f.definitionId
    let selected := fun (i : Nat) => if row[i]!.front == '{' then offered.get[(i,row[i]!)]? else none
    let first := layoutSelectors f b known tokens home selected
    slots.flatMap fun i =>
      first[i]! ++ homes[i]!.tail.flatMap fun site =>
        (layoutSelectors f b known tokens (fun j => if j == i then site else home j) selected)[i]!
  if issued.get.isEmpty then return layouts
  let extra := slots.foldl (init := ({} : Std.HashMap Nat (List Token))) fun out i =>
    (extras i).elim out (out.insert i)
  if extra.isEmpty then return layouts
  let field := layoutSelectors f b args ts (fun _ => f.definitionId) extra.get?
  return layouts ++ slots.flatMap fun i => if extra.contains i then field[i]! else []

/-- Independent quoted columns leave a bare input's supplied name
    attached to its innermost column. Keep the column for all its rows. -/
private def plainWorkerColumn? (loops : List Frame.Family) (inputs : Captured) : Option (String × String) := do
  let supplied := loops.filter fun l => l.names.any fun n => n.front != '`' || inputs.contains n
  let inner :: rest := supplied | none
  let [key] := inner.names.toList | none
  guard (Identifier.valid key && rest.all (·.names == inner.names))
  let a ← inputs[key]?.join
  guard (Identifier.valid a.text && !inputs.contains a.text)
  return (marker a.text,key)

/-- Keep the line in scope and the column that supplied each selected role. -/
private abbrev IssuedHeadings := Std.HashMap String (Nat × String)

/-- Keep the original ordinal of each reachable row. A condition which
    still needs a caller input does not narrow the column. -/
private abbrev WorkerArms := Std.HashMap Nat (Array Nat)

private def workerArms (o : OperandScope) : WorkerArms := Id.run do
  if o.loops.all (·.rows.size ≤ 1) then return {}
  let scopes := o.sites.get.rows
  let some path := Scopes.columnLines? (.pure scopes) o.line o.loops true | return {}
  if path.length == o.loops.length then return {}
  let f := o.family
  let inputs := placeholders f
  let kind := fun (i : Nat) => Frame.FamilyDirective.control? f.body[i]!.toSubstring.trimLeft
  let mut arms : WorkerArms := {}
  for i in path, j in [:path.length] do
    unless kind i == some "if" do continue
    let parent := scopes.sites[i]!
    let yes := (path[j+1]?.bind kind) != some "else"
    let (_, .ok raw) := f.selector i | continue
    let ts := Frame.rowTemplate raw
    let fixed := scopes.groups[parent]!.fixed.get
    let (bindings,check) := guardChoice f.file scopes.groups[parent]! inputs.get ts
    let mut inner : Std.HashSet String := {}
    for g in loopScopes scopes parent do
      let some l := g.loops.head? | continue
      let hidden := inner
      inner := inner.insertMany l.names.toList
      if l.rows.size ≤ 1 then continue
      let .common _ (some key) := l.sites | continue
      if hidden.contains key || fixed.contains key then continue
      let enabled := fun (n : Nat) => (check (bindings.insert key l.rows[n]![0]!)).all (· == yes)
      let depth := g.loops.length
      let keep := (arms.getD depth (Array.range l.rows.size)).filter enabled
      if keep.size < l.rows.size then arms := arms.insert depth keep
  return arms

private def WorkerArms.visible (arms : WorkerArms) (ls : List Frame.Family) :=
  if arms.isEmpty then ls else ls.zipIdx.map fun (l,i) =>
    (arms[ls.length-i]?).elim l (fun rows => {l with rows := rows.map (l.rows[·]!)})

private def workerHeading? (call : IssuedCall) (line : Nat) (heading pad : String)
    (defaulted := false) : Option Frame.ExpandedRow :=
  let use := call.use
  let f := use.family
  let term := use.atLine line call.scopes.get
  let body := #[heading]
  -- A default supplies an earlier heading to the worker at the call.
  -- A heading written directly here belongs to the declaration.
  let firstLine := if defaulted then f.firstLine + line else f.firstLine
  let leaf := {f with body,firstLine,selectors := ⟨_,rfl⟩,literal := ⟨_,rfl⟩}
  (leaf.expandRow 0 term.bindings pad term.keys use.privateRoots (indent := 0)).toOption

/-- Bind one row per column to locate each declaration. Review reads all
    cells of the selected columns without expanding their product. -/
private def firstWorker (depth : Nat) (tables : Frame.Family.Scope) (file : String)
    (tokens : Array Token) (pick : Nat → Nat)
    (pending : Option Frame.RowBinding.Context := none) : Except String (Array Token) := do
  match depth with
  | 0 => Frame.Logical.Static.expand pending tables file tokens
  | n+1 =>
    let (.family selection,first) ← Frame.Logical.Static.read tables file tokens 0 | throw "expected a column"
    let body ← Frame.Logical.Static.area tables file tokens 0 first
    let source := tokens.extract first body.stop
    let i := pick n
    let sites : Frame.FamilySites selection.names := match selection.sites with
      | .cells keys rows covers => .cells keys (rows.extract i (i+1)) covers
      | s => s
    let row := {selection with sites,rows := selection.rows.extract i (i+1)}
    Frame.RowBinding.foldM pending 0 tokens[0]!.line first source body.shift row tables #[] tokens
      fun _ _ bound context => firstWorker n tables file (bound.push tokens.back!) pick (some context)

private def boundWorkerRoles (f : Frame.DeclarationFamily) (sites : Array Frame.RowOrigin)
    (columns : List Nat) (loops : List Frame.Family) (ts input bound : Array Token)
    (pick : Nat → Nat) : Option IssuedHeadings := do
  let i ← bound.findIdx? (·.text == "fn")
  let mut chosen : IssuedHeadings := {}
  for a in (Frame.Logical.workerNames ts 2).roles, t in (Frame.Logical.workerNames bound (i+2)).roles do
    let id := t.toSite
    if id.sourceLine > columns.length then continue
    let j := columns.length-id.sourceLine
    let some l := loops[j]? | continue
    let mut index := 0
    if l.names.size > 1 then
      let some start := input.findIdx? (·.line == id.sourceLine) | continue
      let .ok (.family group,_) := Frame.Logical.Static.read {sites} f.file input start | continue
      let some origin := group.origins (pick j) | continue
      let some k := group.names.findIdx? (fun s => (origin s).any (·.sourceColumn == id.sourceColumn)) | continue
      index := k
    let some slot := l.names[index]? | continue
    let line := columns[id.sourceLine-1]!+1
    chosen := chosen.insert (selectorName a) (line,slot)
  return chosen

/-- Project a supplied heading in just its enclosing declaration rows.
    Omitted syntax enters the lexical scope at its own default. -/
private def issuedWorkerRoles (arms : WorkerArms) (o : OperandScope) (h : SuppliedHeading)
    (inputs : Captured) (ts : Array Token) (pending? : Option String := none)
    (row? : Option (Nat × Nat) := none) : Option IssuedHeadings := do
  let f := o.family
  let scopes := o.sites.get.rows
  let i ← scopes.sites[o.line]?
  let groups := (loopScopes scopes i).reverse
  let columns := groups.map (·.site)
  let tuples := groups.filterMap (·.tuple?)
  let bindings := f.parameters.foldl (init := ({} : Keys)) fun m p =>
    let text := (inputs[p.key]?.join.map (·.text)).getD p.key
    -- An unnamed tuple can discard its own cells while the heading
    -- reads another column. Keep the issued tuple's arity.
    let tuple? := if text.front == '(' || tuples.isEmpty then none else
      tuples.find? (fun (key,_) => key == Frame.Family.roleKey p.key)
    m.insert p.key (tuple?.elim text fun (_,n) => "(" ++ ",".intercalate (List.replicate n "_") ++ ")")
  let keys := bindings.map fun name text =>
    if pending? == some name then
      ({holes := [(0,{width := text.length,pending? := some (.via none [])})]} : Frame.LocalKey)
    else {}
  let omitted := h.defaultKey?.toList.map fun k => (⟨k,h.text,none⟩ : Frame.DeclarationFamily.DefaultInput)
  let u := {name := "",family := f,bindings,values := declarationCaptures f,keys,omitted : Frame.DeclarationFamily.Use}
  let use := (u.scoped f.firstLine {root := 0}).completed false
  let call : IssuedCall := {use}
  let rows ← (call.rows columns #[]).toOption
  let pad := String.mk (List.replicate (2*rows.size+2) ' ')
  let heading ← workerHeading? call o.line (h.defaultKey?.getD h.text) pad h.defaulted
  let e := Frame.Expansion.pack (rows.push heading)
  let raw ← (lex f.file e.source 1).toOption
  let input := Frame.Logical.privateTokens e.sites raw
  let pick := fun i =>
    let selected := row?.elim 0 (fun (j,r) => if i == j then r else 0)
    (arms[columns.length-i]?).elim selected (·[selected]!)
  let bound ← (firstWorker rows.size {sites := e.sites} f.file input pick).toOption
  boundWorkerRoles f e.sites columns o.loops ts input (Frame.Logical.renderedNames bound) pick

/-- Reopen a public column binder at its call. The same name can be
    supplied directly or forwarded as a hole from an earlier operand. -/
private def offeredWorkerRoles (arms : WorkerArms) (o : OperandScope) (h : SuppliedHeading)
    (inputs : Captured) (ts : Array Token) (key : String) : Option (List (Nat × String)) := Id.run do
  let root := leadingName key
  let name := Frame.Family.roleKey root
  if !Identifier.valid name then return none
  -- A caller may give an earlier ordinal a name even when its
  -- default is a number. Bind those open columns by their formals.
  let inputs := inputs.filter fun k value =>
    !(value.any (fun a => !Frame.Family.inputName (Frame.Family.unbraced a.text)) &&
      (o.links.get[k]?).any (·.kind == .caller) &&
      o.loops.any (fun l => l.names.any (fun n => Frame.Family.roleKey n == Frame.Family.roleKey k)))
  -- An ordinal has no cell site. Stop once every source slot is known.
  let count := o.loops.foldl (fun n l =>
    n + (if l.sites matches .common _ (some _) then l.names.size-1 else l.names.size)) 0
  let mut issued := false
  let mut chosen := []
  -- A public tuple can name any one position after the role.
  -- Bind the first position to find the selected header, then
  -- keep the cell suppliers at every interchangeable position.
  if key.front == '{' || (o.links.get[key]?).any (·.kind == .caller) then
    let scopes := o.sites.get.rows
    for g in loopScopes scopes (scopes.sites[o.line]?.getD 0) do
      let some (binder,width) := g.tuple? | continue
      let some p := o.family.parameters.find? (fun p => Frame.Family.roleKey p.key == binder) | continue
      unless (o.links.get[p.key]?).any (·.kind == .caller) do continue
      let args := o.family.parameters.foldl (init := inputs) fun m role =>
        if !role.input.captured && (o.links.get[role.key]?).any (·.kind == .caller) then
          m.insert role.key (some {site := o.family.definitionId,text := marker role.key}) else m
      for label in [Frame.Family.unbraced root,marker root] do
        let text := "(" ++ ",".intercalate (label :: List.replicate (width-1) "_") ++ ")"
        let tuple := args.insert p.key (some {site := o.family.definitionId,text})
        let some slots := issuedWorkerRoles arms o h tuple ts | continue
        let some (line,first) := slots[key]? | continue
        if line != g.site+1 then continue
        let some loop := g.loops.head? | continue
        let names := loop.names
        let start := names.idxOf first
        for slot in names.extract start (start+width) do
          chosen := (line,slot) :: chosen
        issued := true
        break
  for p in o.family.parameters do
    if p.input.captured || !(o.links.get[p.key]?).any (·.kind == .caller) then continue
    let target := Frame.Family.roleKey p.key
    unless key.front == '{' || key == p.key do continue
    let named := fun n => Frame.Family.roleKey n == target
    let columns := (arms.visible o.loops).zipIdx.reverse.dropWhile fun (l,_) => !l.names.any named
    if columns.isEmpty then continue
    let quote := "`" ++ name ++ "`"
    let spellings :=
      if name != target && (key.front != '{' || (input? inputs key).isSome) then []
      else if key.front == '{' then [quote,name,marker name,marker quote]
      else [marker name,marker quote]
    let mut offers : List (String × Option (Nat × Nat)) := spellings.map fun s => (s,none)
    if name == target then
      -- A default can name a peer's column before either one binds.
      if h.defaulted then
        for q in o.family.parameters do
          if q.input.captured || q.key == p.key then continue
          let peer := Frame.Family.roleKey q.key
          unless o.loops.any (fun l => l.names.any (fun n => Frame.Family.roleKey n == peer)) do continue
          let text := (inputs[q.key]?.join.map (·.text)).getD q.key
          offers := (marker text,none) :: offers
      -- For two identically spelled binders in a tuple, a supplied
      -- hole can give one binder the distinct name of a cell.
      for (l,_) in columns do
        if (l.names.filter named).size < 2 then continue
        let cells := l.rows[0]?.getD #[]
        let id? := (cells.map Frame.Family.roleKey).find? (fun id => id != name && Identifier.valid id)
        if let some id := id? then offers := (marker id,none) :: offers
    -- A later bare cell may read an earlier column bearing its name.
    -- Select the row of that cell so a preceding quote stays literal.
    for (l,j) in columns.drop 1 do
      for i in [:l.names.size] do
        unless Frame.Family.roleKey l.names[i]! == name do continue
        let some r := l.rows.findIdx? (fun row => row[i]?.any Identifier.valid) | continue
        offers := (l.rows[r]![i]!,if r == 0 then none else some (j,r)) :: offers
    for (text,row?) in offers.eraseDups do
      let args := inputs.insert p.key (some {site := o.family.definitionId,text})
      let origins := if text.front == '{' then [none] else [none,some p.key]
      for pending? in origins do
        let some roles := issuedWorkerRoles arms o h args ts pending? row? | continue
        issued := true
        let some slot := roles[key]? | continue
        unless chosen.contains slot do
          chosen := slot :: chosen
          if chosen.length == count then return some chosen
  return if issued then some chosen else none

/-- Review omitted roles where the worker obtained their names.
    A readable literal role shadows any identically named syntax input. -/
private def workerSettings (f : Frame.DeclarationFamily) (b : Review) (known : Thunk Captured)
    (ts : Array Token) (bound : Bool) (shape : Option Frame.Logical.Header)
    (sites : Thunk ColumnSites := .pure {}) (line := 0)
    (supplied? : Option (Captured × Bool) := none) (links : Thunk Links := .pure {})
    (issued : Thunk IssuedHeadings := .pure {})
    (offers : String → Option (List (Nat × String)) := fun _ => none)
    (selected : WorkerBindings := {}) (arms : WorkerArms := {}) : StateM Reads Unit := do
  let record := fun role => recordRole b role selected.receiver?
  let read := fun (a : Fixed) => record (if supplied?.isSome then a.workerRole?.elim a RoleSource.role else a)
  let names : List String := match shape with
    | none => workerInputs ts known
    | some h => (h.inputs ++ h.outputs).filterMap (fun (p : Frame.Logical.Parameter) => p.typeRole?)
  let live := fun (j : Nat) => arms.visible ((sites.get.rows.at? j).elim [] (·.loops))
  let loops := Thunk.mk fun _ => live line
  let (cells,defaulted) := supplied?.getD ({},false)
  let column := fun k => cells.contains k || loops.get.any (·.names.contains k)
  let boundNames := if cells.isEmpty then known else known.map (·.insertMany cells.toList)
  let plain := loops.map fun ls => plainWorkerColumn? ls known.get
  let select := fun name =>
    selectedRoles b f.definitionId boundNames loops.get name (sites.get.select line name) ()
      (fun _ args role =>
        -- A public list can leave one column open while a sibling
        -- column or earlier syntax input already fixes another.
        if selected.receiver?.isSome && role.text.contains '{' then
          let parts := operandBindings args fun a => a.literal && !a.suppliedColumn
          record {role with text := Frame.Substitution.text role.text parts}
        else record role) (issued := supplied?.isSome && column name)
  let captures := Thunk.mk fun _ => f.parameters.foldl (init := ({} : Keys)) fun names p =>
    if p.input.captured then names.insert p.key (Frame.Family.roleKey p.key) else names
  let complete := fun (key : String) (role : Fixed) =>
    let root := leadingName key
    if root == key then role else
      let fixed := (sites.get.rows.at? line).elim {} (·.fixed.get)
      {role with text := Frame.Substitution.text key (fixed.insert root role.text)}
  let follow := fun (key : String) (atLine : Nat) slot =>
    let ls := live atLine
    selectedRoles b f.definitionId known ls slot (sites.get.select atLine slot) ()
      (fun _ _ role => record (complete key role)) (issued := true)
  for role in selected.roles do record role
  for key in names do
    if selected.operands.contains key then continue
    let openRows := supplied?.isSome && !loops.get.isEmpty
    let choices := if openRows then offers key else none
    for (atLine,slot) in choices.getD [] do follow key atLine slot
    let root := leadingName key
    let raw := Frame.Family.unbraced root
    -- A private place keeps its authored role name. A column may
    -- replace the same hole when the heading is bound in that row.
    if supplied?.isSome && root.front == '{' then
      if let some name := input? captures.get root then
        if let some (atLine,slot) := issued.get[key]? then follow key atLine slot
        else record (complete key {site := f.definitionId,text := name})
        continue
    if openRows then
      unless column root || column raw do
        let pick := fun slot => select (marker slot ++ key.drop root.length)
        let open_ := (input? links.get root).any (·.kind == .caller)
        if open_ || raw != root then
          for loop in loops.get do
            for slot in loop.names do
              if !Frame.Family.bracedName slot && !known.get.contains slot then continue
              let same := Frame.Family.roleKey slot == Frame.Family.roleKey root
              if same && raw == root && (root.front == '`' || slot == marker root) then continue
              -- The caller can also supply the column's name.
              let free := same || choices.isNone && (input? known.get root).isNone
              if open_ || free && (input? links.get slot).any (·.kind == .caller) then pick slot
        if let some role := argument? known.get root then
          if role.workerRole?.isNone && Frame.Family.bracedName role.text && column role.text then
            pick role.text
            continue
    if key.contains '{' then
      let mut name := key
      if supplied?.isSome && Frame.Family.bracedName key then
        if let some (alias,slot) := plain.get then
          if key == alias then
            select slot
            continue
        else if let some (atLine,slot) := issued.get[key]? then
          follow key atLine slot
          continue
        let raw := Frame.Family.unbraced key
        let alias := marker (Source.memberName raw)
        let declared := [raw,"`" ++ raw ++ "`"]
        -- A default binds an earlier input before the call's columns enter scope.
        if defaulted then
          if let some slot := (key :: declared).find? known.get.contains then
            if let some role := argument? known.get slot then read role
            continue
        let slots := key :: declared ++ (if column alias then [alias] else [])
        if let some slot := slots.find? (fun k => column k || known.get.contains k) then
          let role? := if column slot then cells[slot]?.join else argument? known.get slot
          if let some role := role? then
            read role
            continue
          name := slot
      select name
    else
      if supplied?.isSome && !defaulted && column key && known.get.contains key then
        if let some role := cells[key]?.join then read role
        else select key
        continue
      let role? := if bound && shape.isSome then some {site := f.definitionId,text := key}
        else fixedSelection f known.get key
      if let some role := role? then read role

/-- A syntax input can replace the complete parenthesized list.
    Review its groups with the same bindings used when the list was passed. -/
private def workerListSettings (f : Frame.DeclarationFamily) (b : Review) (known : Thunk Captured)
    (ts : Array Token) (sites : Thunk ColumnSites) (line : Nat) : StateM Reads Unit := do
  let some t := ts[2]? | return
  let key := selectorName t
  let some arg := argument? known.get key | return
  unless arg.text.front == '(' do return
  let heading := fun site text => ts.extract 0 2 ++ Frame.rowTemplate (codeTokens site text)
  if let some (i,text) := (input? b.supplied key).bind Link.tuple? then
    if let some o := (← get).tuples[i]? then
      workerSettings o.family b (.pure o.early) (heading o.family.definitionId text) false none o.sites o.line
        (some ({},false)) o.route (selected := {receiver? := some f.definitionId})
      return
  let default? := (f.parameters.find? (·.key == slotName known.get key)).bind (·.default?)
  let text := (default?.filter (·.front == '(')).getD arg.text
  workerSettings f b known (heading arg.site text) false none sites line (some ({},true))

private def matchingTemplates
    (names : String → Array String) (find? : Origin → String → Option Frame.DeclarationFamily)
    (site : Origin) (key : String) : List Selection := Id.run do
  let varies := key.contains '{'
  let lookup := fun name => (find? site name).map fun family =>
    ({file := site.1,name,varies,family} : Selection)
  if !varies then return (lookup key).toList
  let candidates := choices key fun _ => names site.1
  return (candidates.qsort (· < ·)).toList.filterMap lookup

private def templateChoices (f : Frame.DeclarationFamily)
    (choose : Origin → String → List α)
    (known : Thunk Captured) (text : String) : List α := Id.run do
  let args := known.get
  let target? := if text.front == '{' then catalogName f.definitionId args text
    else fixedSelection f args text
  let some a := target? | return []
  -- A caller can fix part of a lexical name by matching a column.
  -- A whole target with that spelling still belongs to the caller.
  if a.spelling?.any (·.caller) then return []
  let key := if text.contains '{' then Source.labelPath (bindLiterals args a.text) else a.text
  return choose a.site key

/-- A caller can dispatch an operand or unpack a parenthesized
    argument list. Assembly can also select from a list before dispatch. -/
private def fragmentOperands (f : Frame.DeclarationFamily) (paren : Bool) (c : Cursor)
    (possible : String → Bool := fun _ => true) (assembly := false) (args : Captured := {}) : List String × Bool := Id.run do
  let mut names := []
  let mut spread := false
  let mut next := c.pos
  let mut depth := 0
  for i in [c.pos:c.tokens.size-1] do
    if i < next then continue
    let root := c.tokens[i]!.text
    if root == "," then continue
    if root == ")" || assembly && root == "]" then
      if depth == 0 then break
      depth := depth-1
      continue
    let group := root == "(" || assembly && root == "["
    let stop := if !group && (c.tokens[i+1]!.text matches "," | ")" | "<eof>") then i+1 else
      Frame.DeclarationFamily.endAt (!paren && depth == 0) {c with pos := i}
    if stop == i then break
    if group && Frame.DeclarationFamily.partner? root == some c.tokens[stop-1]!.text then
      depth := depth+1
      continue
    next := stop
    if !args.isEmpty && (root.contains '{' || root == "." || c.tokens[i+1]!.text == "." || root.front == '`') then
      let text := Frame.DeclarationFamily.tokenText {c with pos := i} stop
      if let some key := rangeKey? args text then
        if key == "." then spread := true else names := key :: names
        continue
    if (root == "." || root == "..") && stop == i+1 then
      spread := true
      continue
    if !assembly && root == "[" && c.tokens[stop-1]!.text == "]" then
      names := Frame.DeclarationFamily.tokenText {c with pos := i} stop :: names
      continue
    if root.front.isDigit || stop == i+1 && !possible root then continue
    let loan := !assembly && root == "&"
    unless loan || Identifier.valid (Frame.Family.roleKey root) true || root.contains '{' do continue
    let (token,extra) := Frame.Logical.signatureAt c.tokens i
    unless i+1+extra == stop do
      if loan || !assembly && depth > 0 then
        let tokens := c.tokens.extract i (stop+1)
        let roles := (Frame.Logical.workerDefaults tokens 0).filter fun t => !(t.text matches "," | ")" | "=" | "::")
        let name := fun (t : Token) => Identifier.valid t.unquoted.text true || t.text.contains '{'
        if roles.all name && roles.any (·.column != c.tokens[i]!.column) then
          let text := Frame.DeclarationFamily.tokenText {c with pos := i} stop
          names := ("fn(" ++ text ++ ")") :: names
      let applied := c.tokens[i+1+extra]!.text == "<" && c.tokens[stop-1]!.text.back == '>'
      let computed := c.tokens[stop-1]!.text == "}" &&
        Frame.Logical.CodeScope.Formula.opener c.tokens (i+1+extra)
      let suffix := c.tokens[i+1]!
      let input := (Frame.Logical.startsSelector suffix || suffix.text == "=") && possible root
      if computed || applied || !assembly && (input ||
          (suffix.text matches "(" | ":") && (selectedForm? args root #["fn"] args.contains).isSome) then
        names := Frame.DeclarationFamily.tokenText {c with pos := i} stop :: names
      continue
    let key := selectorName token
    let raw := Frame.Family.unbraced key
    let captured := Frame.Family.bracedName key && f.parameters.any (fun p => p.input.captured && p.key == raw)
    names := (if captured then raw else key) :: names
  return (names.reverse,spread)

private def matchingFragments (templates : Source.FamilyMap) (sites : List Origin) :=
  let lookup := fun (site : Origin) name => ((templates.getD site.1 {})[name]?).filter (·.statements)
  let names := fun file => (templates.getD file {}).keys.toArray
  let find := matchingTemplates names lookup
  fun site key => if sites.isEmpty then find site key else sites.flatMap fun home => find home key

private def operandChoices (f : Frame.DeclarationFamily) (assembly : Bool)
    (known : Thunk Captured) (text : String) :=
  let choose := templateChoices f fun site key =>
    if !(key.front == '(' || assembly && key.front == '[') then [(site,key)] else
    let tokens := Frame.rowTemplate (codeTokens site key)
    let (keys,_) := fragmentOperands f true {path := site.1,tokens,pos := 1} (assembly := assembly)
    keys.map fun item => (site,Source.labelPath item)
  if text.back != '>' then choose known text else
  let head := Source.Targets.name text
  (choose known head).map fun (site,key) => (site,key ++ text.drop head.length)

private def signatureChoices (f : Frame.DeclarationFamily) (scope : Source.InputTemplates) :=
  let names := fun file => ((scope.imports.definitions.getD file {}).keys.filterMap fun label =>
    (label.dropPrefix? (Frame.Logical.publicKey "")).map Substring.toString).toArray
  templateChoices f (matchingTemplates names scope.before)

private def headerForms := #["fn","proc","signature"]

/-- A syntax input can supply all or part of a header keyword. Read
    the groups it can use without presenting one possible worker as fixed. -/
private def headerForm? (f : Frame.DeclarationFamily) (args : Captured) (key : String)
    (forms : Array String) (loops : List Frame.Family := []) : Option String :=
  selectedForm? args key forms fun n =>
    f.parameters.any (fun p => p.key == n && p.input matches .text) ||
    loops.any (fun l => (l.rows.isEmpty || l.argument?.isSome) && l.names.contains n)

/-- Test the lexical spellings against a counted selector without
    enumerating a possibly large range. Repeated holes share one value. -/
private def countedNames (l : Frame.Family) (lo hi : Nat) (names : Thunk (Array String))
    (key : String) : List String := Id.run do
  if !key.contains '{' then return [key]
  let value := marker l.names.back!
  let index := marker l.names[0]!
  if (key.replace value "").replace index "" == key then return [key]
  let start := (key.takeWhile (· != '{')).length
  let valueFirst := (key.drop start).startsWith value
  let candidates := choices key fun _ => names.get
  return candidates.toList.filter fun n => Id.run do
    let mut number := 0
    -- Adjacent holes can join the value and its zero-based index.
    for c in ((n.drop start).takeWhile Char.isDigit).toList do
      number := number*10 + (c.toNat - '0'.toNat)
      let i := if valueFirst then number else lo+number
      if i ≥ hi then return false
      if i ≥ lo && (key.replace value (toString i)).replace index (toString (i-lo)) == n then return true
    return false

private def outerNames (g : TemplateDeclarations.Scope) (known : Captured) (names : Thunk (Array String))
    (keys : List String) : List String := Id.run do
  if keys.isEmpty || g.dependency.isEmpty then return keys
  let some l := g.loops.head? | return []
  if l.argument?.isSome then return []
  let expand := fun loops : List Frame.Family => keys.flatMap fun key =>
    if !key.contains '{' then [key] else (loopRows (symbolic (.pure known)) (.pure known) loops key).2.toList
  if let first :: more := g.alternatives then
    let supplied := fun (row : Frame.Family) => if row.rows.isEmpty then [] else expand [row]
    return more.foldl (fun both row => both.filter (supplied row).contains) (supplied first)
  if !l.rows.isEmpty then return expand [l]
  let some (lo,hi) := g.bounds?.get | return []
  if lo ≥ hi then return []
  let outer := g.loops.tail.filter fun row => row.argument?.isNone && !row.names.any l.names.contains
  let fixed := if outer.isEmpty then keys else expand outer
  return fixed.flatMap (countedNames l lo hi names)

private def sharedNames (g : TemplateDeclarations.Scope) (yes no : List String) :=
  if yes == no then yes else
  match g.test?.get with
  | some b => if b then yes else no
  | none => yes.filter no.contains

/-- Declarations in this instantiation shadow lexical types or catalogs.
    Preserve its substitutions so Size_tag does not hide Size_{tag}.
    Closed rows also issue the concrete names they always supply. -/
private def issuedNames (f : Frame.DeclarationFamily) (selected : TemplateDeclarations.Scopes)
    (identity : Thunk Frame.Substitution.Bindings) (known : Captured) (inventory : Source.LocalNames.Inventory)
    (members : Source.LocalNames.Inventory → Source.LocalNames.Members) (names : Thunk (Array String)) :
    Array (List String) := Id.run do
  let mut out : Array (List String) := Array.replicate (max 1 selected.groups.size) []
  for (name,_,header) in members inventory do
    let pos := header.number-1
    let k := selected.sites[pos]?.getD 0
    let env := selected.groups[k]?.elim identity.get (·.bindings)
    let row := f.body[pos]!.toSubstring.trimLeft
    let varies := fun key => env.contains key &&
      (selected.groups[k]?.bind fun s => closedKeyword? s (.pure known) key) != some key
    unless literalKind row varies do continue
    let key := if !row.contains '{' && !env.contains name then name else
      let marked := Frame.Substitution.text row.toString (markers env)
      ((members (Source.LocalNames.inventory marked))[0]?.map (·.1)).getD name
    out := out.modify k (key :: ·)
  -- For a caller-selected condition, only names common to both arms are definite.
  -- A caller-supplied collection or bound can leave a loop empty.
  let mut alternatives : Array (List String) := Array.replicate out.size []
  for j in [1:out.size] do
    let i := out.size - j
    let g := selected.groups[i]!
    let keys := out[i]!
    let op := Frame.FamilyDirective.control? g.selector.toSubstring
    if op == some "else" then
      alternatives := alternatives.set! g.parent keys
      continue
    let other := alternatives[g.parent]!
    alternatives := alternatives.set! g.parent []
    let shared := if op == some "if" then sharedNames g keys other else
      outerNames g known names keys
    out := out.modify g.parent (shared ++ ·)
  for i in [1:out.size] do
    let parents := out[selected.groups[i]!.parent]!
    out := out.modify i (· ++ parents)
  return out

/-- A heading can use a family input and a column with the same decoded
    name. Read each row in the scope before its columns are introduced. -/
private def headingScope (env : Keys) (loops : List Frame.Family) (known : Captured) : ColumnScope :=
  let marks := markers env
  if loops.isEmpty || Vive.allDistinct (env.keys.map (Source.memberName ∘ Frame.Family.unbraced)) then
    (marks,loops,{})
  else indexColumns loops marks id id (heading? := some (markers known))

/-- A frame selector can be literal, supplied, or assembled from family
    operands. Keep the spelling of the first component to recover its scope. -/
private def headingFrames (f : Frame.DeclarationFamily) (b : Review) (known : Captured)
    (loops : List Frame.Family) (issued : String → Bool)
    (header : Written) (roots : List String) : List TypeSelection := Id.run do
  unless header.source.contains '%' do return []
  let markers := fun (words : List String) => words.filterMap fun n =>
    if Source.hasMarker n '%' then some (n.drop 1) else none
  let mut keys := markers roots
  if keys.isEmpty || header.source.contains '`' || header.source.contains '{' then
    let bound := fun n => f.names.contains n || loops.any (·.names.contains n)
    if let some words := rawSlots? header.text.get.toSubstring bound then
      keys := markers (words.flatMap Source.Signature.groupWords)
    else if let .ok raw := lex "" header.text.get 1 then
      let ts := Frame.rowTemplate raw
      keys := []
      for i in [2:ts.size] do
        if ts[i-1]!.text == "%" &&
            (["(",",","->","!"].contains ts[i-2]!.text || i-1 == Frame.Logical.argumentStart ts) then
          keys := selectorName (Frame.Logical.signatureAt ts i).1 :: keys
      keys := keys.reverse
  let read := fun (args : Thunk Captured) key => Id.run do
    let some ref := catalogName f.definitionId args.get key | return []
    let names := b.providers ref.site.1
    let hidden := if (input? args.get (leadingName key)).isSome then (fun _ => false) else issued
    let lookup := fun n => if hidden n then none else names.lookup? n
    let pattern := bindLiterals args.get ref.text
    let select := fun n => (Source.issuedFrame? lookup n).map ("%" ++ ·)
    let alternatives := fun p : String =>
      if p.contains '{' && hidden p then [] else matched names select p
    let more := if !pattern.contains '{' then [] else
      (Identifier.qualified pattern).elim [] (alternatives ∘ Prod.fst)
    return alternatives pattern ++ more
  return keys.flatMap (fromLoops read (.pure known) loops)

/-- Mark substitutions before reading type names. Only the spellings
    supplied by an input can replace a lexical declaration. -/
private def headingTypes (f : Frame.DeclarationFamily) (b : Review)
    (identity : Thunk Frame.Substitution.Bindings) (known : Captured)
    (scope? : Option TemplateDeclarations.Scope) (issued : String → Bool)
    (header : Written) (binder : String) (types : List String)
    (shape : Option Frame.Logical.Header := none)
    (reviewed? : Option (Frame.Logical.Parameter → Bool) := none) : List TypeSelection := Id.run do
  let written := header.source
  let names := (b.providers f.file).shadow binder
  let literal := fun n => if issued n then [] else
    (names.nominal? n).toList.map fun key => ({key} : TypeSelection)
  let resolve := fun n => match suppliedPath? known (leadingName n) n with
    | some arg => arg.toList.flatMap (nominalMatches b.providers)
    | none => literal n
  let normal := fun (roots : List String) => roots.flatMap fun n =>
    match scope?.bind (·.column? n) with
    | none => resolve n
    | some cells => (typeRoots (cells.map Frame.TypeNames.expandNotation)).flatMap resolve
  let loops := scope?.elim [] (·.loops)
  let row := written.toSubstring.trimLeft
  let supplied := fun n => (Frame.Family.explicit? known (leadingName n)).isSome
  -- Read a selected constructor directly unless quoting or shorthand
  -- can change which spelling supplied a checked type.
  let dynamic := written.contains '<' && (supplied "array" || supplied "range")
  let direct := dynamic && !(written.any fun c => c == '`' || c == '[' || c == '{')
  let roots := typeRoots types (fun n => direct && known.contains n)
  let frames := headingFrames f b known loops issued header roots
  -- Omit slots already read in their defining scope. A worker with
  -- protected annotations also needs their authored spellings below.
  let slots := fun (h : Frame.Logical.Header) (inherited : Bool) =>
    let read := fun (p : Frame.Logical.Parameter) =>
      if inherited && !p.captured && p.typeRole?.isNone || reviewed?.any (· p) then none else some p.ty
    typeRoots (Analysis.unique (h.declared.filterMap read ++ h.added.filterMap read)) (fun n => direct && known.contains n)
  unless !loops.isEmpty || (written.contains '`' && (roots.isEmpty || roots.any supplied)) ||
      (written.contains '{' && (dataHead row || (row.dropWhile (· != ':')).contains '{')) ||
      (dynamic && !direct) || boundNotation written (fun n => n != "array" && known.contains n) do
    return frames ++ normal (if reviewed?.isSome then shape.elim roots (slots · false) else roots)
  let text := header.text.get
  let (marks,loops,authored) := headingScope (scope?.elim identity.get (·.bindings)) loops known
  let restore := fun n => if authored.isEmpty then n else Frame.Substitution.text n authored
  let terms := typeRoots (patternTypes text marks).2
  let inherited := match shape with
    | some h => slots h true
    | none =>
      -- Data declarations and physical headers have no logical slots.
      let explicit := terms.map fun n =>
        if !n.contains '{' then n else Source.labelPath (((restore n).replace "{" "").replace "}" "")
      roots.filter fun n => !explicit.contains n
  -- An inner row can forward an outer column as part of a name.
  let columns := Thunk.mk fun _ => loops.tail.foldl openColumns known
  let bind := fun (input : Bool) (cell : String × Bool) env =>
    let (text,supplied) := cell
    let leading := input && text.front == '{' && (input? env (leadingName text)).isSome
    (symbolic columns text env,supplied || leading)
  let read := fun (args : Thunk Captured) (cell : String × Bool) => Id.run do
    let (key,input) := cell
    if let some arg := argument? args.get key then
      return nominalMatches b.providers arg
    let some ref := catalogName f.definitionId args.get key | return []
    -- A leading input's default binds before the worker introduces
    -- its type parameters, even if it supplies only part of a name.
    let supplied := input || key.front == '{'
    let names := if supplied then b.providers ref.site.1 else names
    let lookup := fun n => if !supplied && issued n then none else names.nominal? n
    return matched names lookup (bindLiterals args.get ref.text)
  let found := terms.flatMap fun n =>
    if !n.contains '{' then literal n
    else if n.front != '{' && issued (restore n) then []
    else if loops.isEmpty then read (.pure known) (n,false)
    else
      let (args,cells) := loopRows (bind false) (.pure known) loops (n,false) (bind true)
      cells.toList.flatMap fun (ty,input) =>
        if !compoundType ty then read args (ty,input) else
        (typeRoots [ty]).flatMap fun root => read args (root,input)
  return frames ++ found ++ normal inherited

private def readSignatures (f : Frame.DeclarationFamily) (scope : Source.InputTemplates)
    (args : Captured) (loops : Thunk (List Frame.Family)) (written : String) (i : Nat)
    (original : Thunk (Array Token)) (pre ts : Array Token) : Option (Array Selection) := Id.run do
  let issuer : Frame.IssuedSignatures := {
    origin? := fun _ _ => some f.definitionId, lookup? := fun _ n => some {tokens := Frame.Logical.captured n}}
  let mut header := ts
  -- A signature follows a colon or a splice. Ignore interpolation in the worker name alone.
  if written.contains '{' && (written.toSubstring.dropWhile fun c => c != ':' && c != '.').contains '{' then
    let raw := original.get
    header := pre ++ raw.extract (i+1) raw.size
  let mut found := #[]
  let uses := headerGroups f.file header issuer
  if uses.isEmpty then return none
  let loops := loops.get
  for t in uses do
    let names := fromLoops (signatureChoices f scope) (.pure args) loops (selectorName t)
    if loops.any (·.argument?.isSome) then
      -- The open choices precede the defaults. Nested selections
      -- can reach the same signature through several rows.
      let mut seen : Std.HashSet (String × String) := {}
      for u in names do
        let id := (u.file,u.name)
        if seen.contains id then continue
        seen := seen.insert id
        found := found.push u
    else found := names.foldl Array.push found
  return some found

/-- A declaration row can generate a procedure with its own statement
    iterations. Bind the whole outer row before reading that procedure. -/
private def workerRows (b : Review) (site : Origin) (known : Thunk Captured) (links : Links)
    (loops : List Frame.Family) : Array (Captured × Links) :=
  let keys := (loops.flatMap (·.names.toList)).filter (· != "_")
  let (scope,rows) := loopRows (fun xs env => xs.map (substitute · env)) known loops keys
  rows.map fun row => (keys.zip row).foldl (init := (scope.get,links)) fun (args,names) (k,term) =>
    let value := fixedArgument b site scope.get true term
    let link := (input? links term).getD {text := term}
    (args.insert k value,names.insert k link)

private structure CallerUse where
  target : String
  fragments : List String
  suppliedRoot : Bool
  row : Json
  names : List String
  source : String
  operands : Cursor

private structure ComparisonSites where
  groups : Array (Array Nat)
  joined : Array (Nat × Nat)
  nested : Bool

/-- A number can fill a count inside an application and also
    start a comparison. Share choices for repeated applications,
    keeping the surrounding words as well as the open input. -/
private def comparisonSites (cursor shaped : Cursor) (open_ : Token → Bool) : ComparisonSites := Id.run do
  let tokens := shaped.tokens
  let mut groups : Array (Array String × Array Nat) := #[]
  let mut joined : Array (Nat × Nat) := #[]
  let mut end_ := 0
  let mut nested := false
  for i in [cursor.pos+1:tokens.size] do
    unless tokens[i]!.text == "<" do continue
    let root := tokens[i-1]!
    unless Identifier.valid root.text || root.text.front == '`' do continue
    let some stop := Parser.applicationEnd tokens i root tokens[i]! | continue
    unless cursor.tokens.any open_ (i-1) stop do continue
    nested := nested || i < end_
    end_ := max end_ stop
    if tokens[stop]!.text == "." || tokens[stop+1]?.any (·.text == ")") then
      joined := joined.push (i,stop)
    let keys := (cursor.tokens.extract (i-1) stop).map (·.text)
    if let some j := groups.findIdx? (·.1 == keys) then
      groups := groups.modify j fun (names,sites) => (names,sites.push i)
    else groups := groups.push (keys,#[i])
  return ⟨groups.map Prod.snd,joined,nested⟩

/-- A captured comparison needs a right operand. In sizeof<Pair<T,U>>()
    the final close must stay with its opener. Other syntax can still
    supply names and operators when the helper expands. -/
private def ComparisonSites.admits (sites : ComparisonSites) (p : Operand) :=
  !p.input.captured || p.supplied?.isSome || !sites.joined.any fun (start,stop) =>
    start < p.begin_.pos && p.begin_.pos < stop && stop ≤ p.last.pos

private def comparisonView (s : Cursor) (sites : Array Nat) :=
  let tokens := sites.foldl (fun ts i => ts.modify i fun t => {t with text := "<="}) s.tokens
  {s with tokens}

/-- Only a split that can fill the declared inputs matters. Use the
    same attached groups and forwarding boundaries as expansion. -/
private def comparisonCalls (choices : ComparisonSites) (cursor : Cursor)
    (helper : Frame.DeclarationFamily) (paren spread : Bool)
    (read : Cursor → Option NestedUse) : List NestedUse := Id.run do
  let params := helper.parameters
  let groups := if choices.joined.isEmpty || !params.all (·.input.captured) then choices.groups else
    choices.groups.filter fun sites => sites.any fun i => !choices.joined.any (·.1 == i)
  if groups.isEmpty then return []
  let count := fun (s : Cursor) =>
    (Frame.DeclarationFamily.suffix paren (if paren then {s with pos := s.pos+1} else s) s.tokens.size).length
  -- A bare final capture can span several space-separated terms.
  -- A forwarded range can fill zero positions.
  let maximum := if !paren && !spread && params.back?.any (·.input.captured) then cursor.tokens.size
    else params.size + if spread then 1 else 0
  let accept := fun s => (read s).filter fun c => c.operands.all choices.admits
  if groups.size == 1 then return (accept (comparisonView cursor groups[0]!)).toList
  let base := count cursor
  if base ≥ maximum then return []
  let minimum := if spread then 0 else params.countP (!Frame.DeclarationFamily.optional ·)
  -- A range fills the middle. Fix its prefix from the left and
  -- its suffix from the right before sharing unused syntax.
  let independent := groups.all (·.size == 1)
  let groups := if !spread || !independent then groups else
    let pivot := (cursor.tokens.findIdx? (·.text == "..")).getD cursor.tokens.size
    let left := fun (g : Array Nat) => g[0]! < pivot
    (groups.filter left) ++ (groups.filter (!left ·)).reverse
  -- A split inside another application can expose the same comma.
  -- Count that layout directly instead of adding independent gains.
  let gains := groups.map fun sites =>
    if choices.nested then maximum else count (comparisonView cursor sites) - base
  let mut remaining := gains.foldl (· + ·) 0
  -- A range can read unnamed inputs through a default as well as the body.
  let forwards := fun (s : String) => (s.splitOn "..").length > 1 &&
    (lex helper.file s helper.firstLine).toOption.all fun ts => ts.any (·.text == "..")
  let refs := Thunk.mk fun _ =>
    let keys := Frame.Substitution.environment helper.names helper.names
    let used := helper.body.foldl (mentions keys) {}
    helper.parameters.foldl (init := used) fun used p =>
      let used := p.default?.elim used (mentions keys used)
      if let .capture (.value (some ty)) := p.input then mentions keys used ty.val else used
  let shared := !choices.nested && (!spread || independent) && !helper.assembly &&
    !helper.body.any forwards && !params.any (fun p =>
      p.default?.any fun s => forwards s || s == "." && refs.get.contains p.key)
  let dotted := cursor.tokens.any (·.text == ".") cursor.pos
  -- An unchanged layout survives many decisions. Read its spans once.
  let project := fun (s : Cursor) n =>
    let fields := if spread then params else params.extract 0 n
    (Pass.finish (Frame.DeclarationFamily.operands fields) s).toOption.map fun (args,_) =>
      let invalid := args.filterMap fun p => if choices.admits p then none else some p.last.pos
      let parts := dotted && args.any fun p => p.text == "." && refs.get.contains p.key
      let spans := args.map fun p =>
        if parts || p.input.captured || p.supplied?.isSome || refs.get.contains p.key then (p.begin_.pos,p.last.pos)
        else (0,0)
      (invalid,spans)
  let layout := fun s n => (s,n,if shared then Thunk.mk fun _ => project s n else Thunk.pure none)
  let mut layouts := #[layout cursor base]
  let mut through := 0
  for sites in groups, gain in gains, i in [:groups.size] do
    if gain == 0 then continue
    remaining := remaining-gain
    let mut next := #[]
    for item in layouts do
      let (s,n,_) := item
      if n+remaining ≥ minimum then next := next.push item
      let split := comparisonView s sites
      let size := if choices.nested then count split else n+gain
      if size ≤ maximum && size+remaining ≥ minimum then next := next.push (layout split size)
    through := max through sites[sites.size-1]!
    let stop := if spread then 0 else groups[i+1]?.elim cursor.tokens.size (·[0]!)
    unless shared && next.size > 1 && (spread || through < stop) do
      layouts := next
      continue
    -- Once later choices are in the tail, only arity and read inputs matter.
    layouts := #[]
    let mut seen : Std.HashSet (Nat × List (Nat × Nat)) := {}
    for item in next do
      let (_,n,spans?) := item
      if let some (invalid,spans) := spans?.get then
        if invalid.any (· ≤ stop) then continue
        let (present,keys) := seen.containsThenInsert (n,spans)
        if present then continue
        seen := keys
      layouts := layouts.push item
  return layouts.toList.filterMap fun (s,n,_) => if n == base then none else accept s

/-- Calls share spellings that can delimit an application or supply a range. -/
private structure HelperInputs where
  values : Captured := {}
  delimiters : Thunk Keys := Thunk.mk fun _ =>
    values.filterMap fun _ v => v.bind fun a =>
      if a.text == "." || a.text == ".." || a.text.contains '<' || a.text.contains '>' then some a.text else none

/-- A syntax input can delimit an application or stand for a range.
    Read known spellings, keeping each part at the original operand. -/
private def suppliedTokens (parts : Keys) (cursor : Cursor) :
    Option (Cursor × Array Nat) := do
  guard (!parts.isEmpty)
  let mut tokens := #[]
  let mut index := #[]
  let mut substituted := false
  for i in [cursor.pos:cursor.tokens.size] do
    let t := cursor.tokens[i]!
    let text := substitute t.text parts
    if text == "." && tokens.back?.any (fun (p : Token) => p.text == ".") &&
        Frame.Template.adjacent cursor.tokens (i-1) &&
        Frame.Substitution.text (cursor.tokens[i-1]!.text ++ t.text) parts == ".." then
      tokens := tokens.modify (tokens.size-1) fun p => {p with text := ".."}
      substituted := true
    else if text == t.text then
      tokens := tokens.push t
      index := index.push i
    else
      substituted := true
      let xs ← (lex cursor.path text t.line).toOption
      for x in xs.pop do
        tokens := tokens.push {t with text := x.text}
        index := index.push i
  guard substituted
  return ({cursor with tokens,pos := 0},index)

private def applicationHole (t : Token) := t.text.contains '{' && t.text.contains '}' && !(t.text.back matches '"' | '`')

private def applicationShape (c : Cursor) :=
  {c with tokens := c.tokens.map fun t => if applicationHole t then {t with text := "T"} else t}

private def openAngles (args : Captured) (loops : List Frame.Family) (source shaped : Cursor) :=
  Thunk.mk fun _ => comparisonSites source shaped fun t =>
    applicationHole t || args.contains t.text || loops.any (·.names.contains t.text)

private def listOperand? (tuples : Array OperandScope) (list : Nat × String) : Option (OperandScope × Cursor) := do
  let owner ← tuples[list.1]?
  let tokens := Frame.rowTemplate (codeTokens owner.family.definitionId list.2)
  return (owner,{path := owner.family.file,tokens})

private def rangeSlots (keys : List String) (loops : List Frame.Family) :=
  ((keys ++ loops.flatMap (·.names.toList)).eraseDups.toArray.qsort (· < ·)).toList

private def forwardedOperands (row : Json) (source : String) (slots : List String) :=
  if slots.isEmpty then (row,source) else
    (row.setObjVal! "forwarded" (toJson slots),source ++ " (" ++ ",".intercalate slots ++ ")")

private structure ListOffer where
  owner : OperandScope
  words : List String
  row? : Option Json
  layouts : List TypeSelection

/-- A default sees earlier inputs. A later statement row in the same
    fragment can still bind a name that the default forwards. -/
private def OperandScope.inRows (o : OperandScope) (f : Frame.DeclarationFamily)
    (loops dispatch : List Frame.Family) (sites : Thunk ColumnSites) :=
  if loops.isEmpty || o.family.definitionId != f.definitionId then o
  else {o with loops,dispatch,sites}

private abbrev ListOffers := Std.HashMap (Bool × Nat × List (Nat × String)) (List ListOffer)

/-- A relay can wrap an earlier list among other operands. Visit each
    written list once with its own input spellings and declaration scope. -/
private def retainedLists (b : Review) (tuples : Array OperandScope) (caller : OperandScope)
    (names : List String) (assembly : Bool) (site : Nat) :
    StateM ListOffers (List ListOffer) := do
  if tuples.isEmpty then return []
  let lists := fun (links : Thunk Links) (names : List String) =>
    names.filterMap fun name => (input? links.get name).bind Link.tuple?
  let roots := lists caller.route names
  if roots.isEmpty then return []
  let key := (assembly,site,roots)
  if let some found := (← get)[key]? then return found
  let inspect := fun key => (listOperand? tuples key).map fun (owner,c) =>
    let view := if !c.tokens.any (·.text == "<") then c else
      let sites := openAngles owner.early owner.loops c (applicationShape c)
      sites.get.groups.foldl comparisonView c
    let (words,range) := if key.2 == "." || key.2 == ".." then ([],true)
      else if !assembly && key.2.front == '[' then ([key.2],false)
      else fragmentOperands owner.family true {view with pos := 1} (assembly := assembly) (args := owner.early)
    let slots := if !range then [] else
      let visible := owner.family.locals.visible owner.line (inputKeys owner.family owner.early)
      rangeSlots visible.keys owner.loops
    let owner := if !range then owner else owner.inRows caller.family caller.loops caller.dispatch caller.sites
    -- Lists from different sites can carry the same name at different prices.
    let (row,source) := forwardedOperands (Json.mkObj [("operands",.str key.2)]) key.2 slots
    let view := (projectedOperands b owner tuples).1
    let reads := expressionReads owner.family b view.local_ owner.links owner.inputs view.loops
      owner.procedural source (operands? := some c)
    let reads := if range || reads.layouts.isEmpty then reads else
      let input := names.find? fun n => (input? caller.route.get n).bind Link.tuple? == some key
      input.elim reads fun n =>
        -- The caller can inspect literal names in the group. Its
        -- computed names were selected together at the original call.
        let layouts := match (input? caller.links.get n).filter (·.expression?.isSome) with
          | some a => reads.layouts.filter (·.selector?.isNone) ++ a.layouts
          | none => inputLayouts b (inputFields b b.callPath?) n reads.layouts
        {reads with layouts}
    let row? := if slots.isEmpty && reads.layouts.isEmpty && reads.direct.isEmpty && reads.columnTypes.isEmpty
      then none else some (reads.report row b.display)
    (⟨owner,words ++ slots,row?,reads.layouts⟩ : ListOffer)
  let next := fun (row : Option ListOffer) =>
    row.elim [] fun offer => lists offer.owner.route offer.words
  let found := (Analysis.Reachable.collectFromRoots roots inspect (fun row => .ok (next row))
    Option.toList).toOption.getD []
  modify (·.insert key found)
  return found

/-- Review the caller's choice and read each known helper's own parameters. -/
private def nestedUses (templates : Source.FamilyMap) (f : Frame.DeclarationFamily) (b : Review)
    (given : HelperInputs) (links : Thunk Links) (target? : Option Token)
    (loops selectors : List Frame.Family) (tuples : Array OperandScope) (line : Nat)
    (allNames : Unit → List String) (assembly := false) (columnSources : Thunk ColumnSites := .pure {}) :
    Parse (Option OperandScope × Option CallerUse × List NestedUse) := do
  let args := given.values
  expect "expand"
  let root ← peek
  let token ← if target?.isSome then take else reference
  let key := selectorName (target?.getD {token with role := .spelling root.text})
  let cursor ← get
  let copied? := if tuples.isEmpty || cursor.pos+2 != cursor.tokens.size then none else
    ((input? links.get cursor.tokens[cursor.pos]!.text).bind suppliedList?).bind (listOperand? tuples)
  let original := cursor
  let cursor := copied?.elim cursor Prod.snd
  let owner? := copied?.map fun (owner,_) => owner.inRows f loops selectors columnSources
  let issuer := owner?.elim f (·.family)
  let bindings := owner?.elim given fun o => {values := o.early}
  let columns := owner?.elim loops (·.loops)
  let visible := Thunk.mk fun _ => issuer.locals.visible (owner?.elim line (·.line)) (rangeInputs issuer bindings.values)
  let origin? : Option Frame.RowOrigin := if cursor.tokens.any (·.text == "..") cursor.pos then
    some {number := 0,caller := visible.get}
  else none
  -- During expansion the type reader sees completed names. Give it
  -- that shape to delimit commas in an application, then recover
  -- the authored operands from the same token positions.
  let angles := cursor.tokens.any (·.text == "<") cursor.pos
  let openTypes := angles && cursor.tokens.any applicationHole cursor.pos
  let shaped := if openTypes then applicationShape cursor else cursor
  let recover := fun (p : Operand) =>
    if omitted p || p.supplied?.isSome then p else
    let begin_ := {cursor with pos := p.begin_.pos}
    let text := if p.input.captured then "" else Frame.DeclarationFamily.tokenText begin_ p.last.pos
    {p with begin_,text,last := {cursor with pos := p.last.pos}}
  let bound := rowReads selectors key
  -- A leading column supplies the target’s scope. A literal prefix
  -- before a column still belongs to this helper.
  let origins := if assembly && bound then columnSources.get.select line key else {}
  let known := Thunk.pure args
  let (scope,rows) := if bound then loopRows (symbolic known) known selectors key else (known,#[key])
  let choices := openAngles bindings.values columns
  let sites := choices cursor shaped
  let caller? : Option CallerUse := do
    guard (bound || key.contains '{' || args.contains (if target?.isSome then leadingName key else root.text))
    let inputs := publicLinks links.get
    let chosen := fun term => !(mentions inputs {} term).isEmpty
    guard (rows.any chosen || bound && selectors.any (·.argument?.any chosen))
    let env := linkBindings links.get
    let source := Frame.DeclarationFamily.tokenText cursor (cursor.tokens.size-1)
    let written := if owner?.isNone then source else original.tokens[original.pos]!.text
    let target := substitute key env
    let row := reportOperand (Json.mkObj [("target",.str target)])
      "operands" written (substitute written env)
    -- A caller's helper can name local static words as well as inputs.
    let paren := cursor.tokens[cursor.pos]?.any (·.text == "(")
    let operands := if paren then {shaped with pos := cursor.pos+1} else shaped
    -- A literal prefix keeps the selected target in the defining
    -- file. Only a supplied leading name can reach a caller's helper.
    let root := leadingName key
    let suppliedRoot := (input? inputs root).isSome || bound &&
      selectors.any fun l => (Frame.Family.boundNames true l.names.toList).contains root
    -- A relay can bind the target to a lexical prefix such as
    -- Read_{key}. Its helpers already have applied input reports.
    let anchored := (input? links.get root).any fun a => a.text.front != '{' && (leadingName a.text).contains '{'
    let (words,spread) := if !suppliedRoot || anchored then ([],false) else
      let visible := templates.getD issuer.file {}
      let lexical := b.names issuer.file
      let dispatch := owner?.elim selectors (·.dispatch)
      let column := fun name => columns.any (fun l => l.names.contains name || l.names.contains (marker name))
      let possible := fun (name : String) =>
        !assembly && (!issuer.roles.isEmpty || column name) ||
        !dispatch.isEmpty || name.front == '`' || name.contains '{' ||
        visible.contains name || lexical.procedures.contains name || (argument? bindings.values name).isSome ||
        !assembly && (lexical.codes.contains name || lexical.tables.contains name)
      -- A comparison can expose a whole name between commas. Splitting
      -- every open application keeps those names without enumerating arities.
      let view := if angles then sites.get.groups.foldl comparisonView cursor else cursor
      fragmentOperands issuer paren {view with pos := operands.pos} possible assembly bindings.values
    let range := spread || origin?.isSome &&
      (Frame.DeclarationFamily.suffix paren operands operands.tokens.size).contains true
    let names := if range then allNames () else [key,written]
    let slots := if !range || !suppliedRoot then [] else
      rangeSlots visible.get.keys (copied?.elim columns (·.1.loops))
    let (row,source) := forwardedOperands row source slots
    let fragments := if anchored then [] else words ++ slots
    return {target,suppliedRoot,row,names,source,fragments,operands := cursor}
  let supplied := Thunk.mk fun _ => (suppliedTokens bindings.delimiters.get cursor).map fun (source,index) =>
    let c := applicationShape source
    -- Equal defaults can come from independently overridable inputs.
    let written := {source with tokens := index.map (cursor.tokens[·]!)}
    -- A marker from a default can supply only preceding bindings.
    let range? : Option (Frame.RowOrigin × Option OperandScope) := if tuples.isEmpty then none else do
      let i ← c.tokens.findIdx? (·.text == "..")
      let route := owner?.elim links (·.route)
      let text := written.tokens[i]!.text
      if text == "." then return ({number := 0,caller := visible.get},none)
      let key := (rangeKey? bindings.values text).getD text
      let (n,_) ← (input? route.get key).bind Link.tuple?
      let owner ← tuples[n]?
      let f := owner.family
      return ({number := 0,file := some f.file,statement? := some f.definitionId,caller := inputKeys f owner.early},
        if f.definitionId == issuer.definitionId then none else some owner)
    (c,index,choices written c,range?.map Prod.fst <|> origin?,range?.bind Prod.snd)
  let read (text : String) (row? : Option (String × String)) (enclosing? : Option (Captured × Links) := none) :=
    let scope := enclosing?.elim scope fun pair => .pure pair.1
    (templateChoices f (matchingFragments templates (origins.read text)) scope text).flatMap fun item =>
      let read := fun (origin? : Option Frame.RowOrigin) (authored : Bool) (c : Cursor) => do
        let (operands,_) ← (Pass.finish (Frame.DeclarationFamily.operands item.family.parameters origin?) c).toOption
        let operands := if authored then operands else operands.map recover
        let row? := if owner?.isSome then none else row?
        let enclosing? := if owner?.isSome then none else enclosing?
        return ({toSelection := item,target := text,operands,row?,enclosing?} : NestedUse)
      let alternatives := fun (origin? : Option Frame.RowOrigin) (c : Cursor) (base? : Option NestedUse) (sites : Thunk ComparisonSites) raw =>
        let paren := Frame.DeclarationFamily.argumentList item.family.parameters origin?
          (Frame.DeclarationFamily.atToken c.tokens c.pos)
        if paren && origin?.isNone && base?.any (fun use => !use.operands.any omitted) then [] else
          comparisonCalls sites.get c item.family paren origin?.isSome (read origin? raw)
      let call? := read origin? (!openTypes) shaped
      let calls := call?.toList ++ if angles then alternatives origin? shaped call? sites false else []
      match supplied.get with
      | none => calls
      | some (c,index,options,origin?,marker?) =>
        -- Supplying one opener can leave an independent comparison open.
        -- Read both forms before mapping their inputs to the written call.
        let base? := read origin? true c
        let extra := base?.toList ++ alternatives origin? c base? options true
        let span := fun (p : Operand) => if p.supplied?.isSome then none else some (p.begin_.pos,p.last.pos)
        calls ++ extra.filterMap fun use => do
          let operands := use.operands.map fun p =>
            if omitted p || p.supplied?.isSome then p else
            let begin_ := {cursor with pos := index[p.begin_.pos]!}
            let last := {cursor with pos := index[p.last.pos-1]!+1}
            recover {p with begin_,last}
          guard (!calls.any fun prev => prev.operands.map span == operands.map span)
          return {use with operands,marker?}
  if !selectors.isEmpty && selectors.length < loops.length then
    let workers := workerRows b f.definitionId known links.get selectors
    return (owner?,caller?,workers.toList.flatMap fun pair => read key none (some pair))
  if !bound || rows == #[key] then return (owner?,caller?,read key none)
  let uses := rows.toList.flatMap fun name => read name (some (key,name))
  if !selectors.any (·.argument?.isSome) then return (owner?,caller?,uses)
  -- An override and a default row can select the same helper.
  let varying := Std.HashSet.ofList ((uses.filter (·.varies)).map fun u => (u.file,u.name))
  return (owner?,caller?,uses.map fun u => {u with varies := varying.contains (u.file,u.name)})

private theorem fewerFamilies {available : Std.HashSet Origin} {g : Origin} (h : g ∈ available) :
    (available.erase g).size < available.size := by
  rw [Std.HashSet.size_erase,if_pos h]
  have size := Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,h⟩
  simp only [Std.HashSet.isEmpty_eq_size_eq_zero,beq_eq_false_iff_ne] at size
  omega

private abbrev Dependencies := Std.HashMap String (List String)

private def readsFrom (inputs : Dependencies) :=
  let names := inputs.map fun k _ => k
  fun text => (mentions names {} text).toList.flatMap (inputs.getD · [])

private def throughRow (inputs : Dependencies) (l : Frame.Family) :=
  let read := readsFrom inputs
  l.names.toList.zipIdx.foldl (init := inputs) fun values (key,i) =>
    let cells := l.argument?.toList ++ l.rows.toList.filterMap (·[i]?)
    values.insert key (cells.flatMap read).eraseDups

/-- Return to the review loop when entering a helper and resuming its
    caller. A continuation keeps the remaining rows and sibling inputs. -/
private inductive ReviewStep (σ : Type) where
  | done (result : σ)
  | more (resume : Unit → ReviewStep σ)

private def ReviewStep.finish : ReviewStep σ → σ
  | .done result => result
  | .more resume => ReviewStep.finish (resume ())

private inductive ReviewVisit (σ α : Type) where
  | ready (value : α) (state : σ)
  | call (visit : (α → σ → ReviewStep σ) → ReviewStep σ)

@[inline] private def ReviewVisit.resume (visit : ReviewVisit σ α) (k : α → σ → ReviewStep σ) :=
  match visit with
  | .ready x s => k x s
  | .call run => run k

private def ReviewScan (σ α : Type) := σ → ReviewVisit σ α

private instance : Monad (ReviewScan σ) where
  pure := .ready
  bind visit f s := match visit s with
    | .ready x s => f x s
    | .call run => .call fun k => run fun x s => (f x s).resume k

private instance : MonadStateOf σ (ReviewScan σ) where
  get s := .ready s s
  set s _ := .ready () s
  modifyGet f s :=
    let (x,s) := f s
    .ready x s

private instance : MonadLift (StateM σ) (ReviewScan σ) where
  monadLift m := modifyGet m

@[inline] private def ReviewScan.call (child : Unit → ReviewScan σ α) : ReviewScan σ α :=
  fun state => .call fun k => .more fun _ =>
    (child () state).resume fun x next => .more fun _ => k x next

private def ReviewScan.finish (scan : ReviewScan σ α) (initial : σ) :=
  ((scan initial).resume fun _ => ReviewStep.done).finish

private abbrev HeaderScan := ReviewScan Reads

/-- A helper can fill a hole that its inputs leave unclaimed. -/
private def unclaimed (f : Frame.DeclarationFamily) :=
  let names := Thunk.mk fun _ => syntaxKeys f
  fun (text : String) => Id.run do
    unless text.contains '{' do return []
    let ts := codeTokens f.definitionId text
    let mut keys := []
    for i in [:ts.size] do
      if Frame.Template.hole ts i then
        let key := marker ts[i+1]!.text
        if (input? names.get key).isNone then keys := key :: keys
    return keys

/-- A syntax operand selects columns when the fragment reads it.
    Captured values and places already use their operands at the call. -/
private def directInputs (call : NestedUse) (inputs : Dependencies) (projected : Bool) :=
  if !projected then inputs.values else
  call.operands.filterMap fun p => if p.input.captured then inputs[p.key]? else none

/-- Find the unclaimed holes of a call. With operand groups, project
    each joint requirement back to the inputs that satisfy it. -/
private def inputRequirements (b : Review) (templates : Thunk Source.FamilyMap)
    (available : Std.HashSet Origin) (call : NestedUse) (words? : Option (List (Array String)))
    (projected := false) : ReviewScan (List (List String)) Unit := do
  let f := call.family
  let mut inputs : Dependencies := {}
  let readNames := fun (env : Dependencies) =>
    let read := readsFrom env
    if !projected then read else fun text =>
      read text ++ ((holeNames text).toList.filter fun k => (input? env (marker k)).isNone)
  for (p,row) in call.operands.zip (words?.getD []) do
    let names := if omitted p then readNames inputs p.text else
      if projected then row.toList else row.toList.map Frame.Family.roleKey
    inputs := inputs.insert p.key (inputs.getD p.key [] ++ names)
  let read := if words?.isSome then readNames inputs else unclaimed f
  modify (directInputs call inputs projected ++ ·)
  for p in call.operands do
    if words?.isNone && omitted p then modify (read p.text :: ·)
    if let .capture (.value (some ty)) := p.input then modify (read ty.val :: ·)
  let scope := Thunk.mk fun _ =>
    let given := call.operands.foldl (init := ({} : Captured)) fun m p =>
      if omitted p then m else m.insert p.key none
    ({values := fixedInputs f b given true} : HelperInputs)
  let selectors := Thunk.mk fun _ => (scopedSelectors f b scope.get.values (placeholders f) none).get
  let mut endRow := 0
  for j in [:f.body.size] do
    if j < endRow then continue
    let (next,source) := Frame.FamilyBody.group f.body j
    endRow := next
    unless Frame.FamilyDirective.invokes source.toSubstring do
      -- A selector or closure heading can constrain several inputs.
      -- Ordinary value expressions leave their requirements independent.
      let inlineBody := source.contains '>' && (lex f.file source 1).toOption.any Frame.Logical.hasBodyMarker
      if projected && !projectedDirective source.toSubstring.trimLeft then
        for cell in Source.tokens source do modify (read cell :: ·)
      else if projected || !f.statements || inlineBody || Frame.FamilyDirective.starts source.toSubstring.trimLeft "static" ||
          f.body[next]?.any (fun row => Frame.FamilyBody.padding row > Frame.FamilyBody.padding f.body[j]!) then
        modify (read source :: ·)
      else if source.contains '{' && Vive.Text.hasPair source ':' then
        for selector in operandGroups source true (spelled := true) do
          if selector.contains "::" then modify (read (String.join selector.toList) :: ·)
      continue
    if words?.isNone then modify (read source :: ·)
    let loops := (selectors.get.at? j).elim [] (·.loops)
    let together := if loops.isEmpty then read else readNames (loops.reverse.foldl throughRow inputs)
    -- A forwarding call can pass many independent inputs. Project
    -- each requirement back to its operands before combining choices.
    let ts := ((lex f.file source f.definitionId.2).toOption.map Frame.rowTemplate).getD #[]
    let parse := nestedUses templates.get f b scope.get (.pure {}) none [] [] #[] j fun _ => []
    if let .ok ((_,none,[child]),_) := Pass.finish parse {path := f.file,tokens := ts} then
      if _found : child.family.definitionId ∈ available then
        let supplied := words?.map fun _ => child.operands.map fun p =>
          if omitted p then #[] else (together (operandText p)).toArray
        ReviewScan.call fun _ => inputRequirements b templates (available.erase child.family.definitionId) child supplied projected
        continue
    -- A helper selected by the caller can request several roles with `..`.
    let roles := if ts.any (·.text == "..") then inputs.values.flatten else together source
    modify (roles :: ·)
termination_by available.size
decreasing_by exact fewerFamilies _found

/-- Each catalog requirement needs only its own joint choice of columns.
    Include the helper name whenever a row selects that helper. -/
private def projectedGroups (b : Review) (templates : Thunk Source.FamilyMap)
    (available : Std.HashSet Origin) (call : NestedUse) (whole : Bool) : Array (Array String) := Id.run do
  let words := call.operands.map fun p =>
    if omitted p then #[] else
    let name := operandText p
    if whole && call.family.statements && !p.input.captured && Frame.Family.inputName name then #[name] else holeNames name
  let target := holeNames (call.row?.elim call.target (·.1))
  let mut groups := #[target]
  for names in (inputRequirements b templates available call (some words) true).finish [] do
    let needs := (target.toList ++ names).eraseDups.toArray
    unless groups.any (fun larger => needs.all larger.contains) do
      groups := (groups.filter fun smaller => !smaller.all needs.contains).push needs
  return groups

private structure ColumnDemand where
  holes : Array String
  exact : Array String := #[]
  settled : List String := []
  hidden : Keys := {}

/-- A whole syntax operand reads its matching tuple field or stays
    lexical. All uses of its spelling in a requirement choose together. -/
private def wholeCalls (scope : TemplateDeclarations.Scope) (call : NestedUse)
    (keys : Array String) : Array ColumnDemand := Id.run do
  if keys.isEmpty || scope.selected?.isNone || !call.family.statements then return #[{holes := keys}]
  let required := Core.deferredIndex fun _ => call.operands.toArray.flatMap fun p =>
    if omitted p then #[] else (holeNames (operandText p)).filter keys.contains
  let names := (call.operands.filterMap fun p => do
    let raw := operandText p
    guard (!omitted p && !p.input.captured && Frame.Family.inputName raw && keys.contains raw)
    return raw).eraseDups
  if names.isEmpty then return #[{holes := keys}]
  let mandatory := keys.filter fun n => !names.contains n || required.get.contains n
  let selected := (scope.selected?.getD fun _ _ => #[]) mandatory names.toArray
  -- A protected input may already supply the marked spelling.
  let mandatory := mandatory.filter fun name =>
    !names.any (fun raw => Frame.Family.roleKey raw == Frame.Family.roleKey name) ||
      selected.any (·.1 == marker name) || scope.loops.any (·.names.contains (marker name))
  let slots := Std.HashSet.ofArray (selected.map fun (_,choice) => (choice.header,choice.key))
  let roles := Std.HashSet.ofArray (selected.filterMap fun (k,_) =>
    if mandatory.contains (Frame.Family.unbraced k) && !scope.loops.any (·.names.contains k)
    then some (Frame.Family.roleKey k) else none)
  let mut picks : Array (List String) := #[[]]
  for name in names do
    if (bareColumn? scope required name).isNone then continue
    let role := Frame.Family.roleKey name
    let quoted := "`" ++ role ++ "`"
    let chosen := picks.filterMap fun chosen => do
      let distinct := (roles.insert role).insertMany (chosen.map Frame.Family.roleKey)
      guard (distinct.size <= slots.size)
      return name :: chosen
    let forced := name == quoted && required.get.contains name && selected.any (·.1 == marker name)
    picks := if forced then chosen else picks ++ chosen
  -- Two spellings of one role have already been assigned together.
  -- A later hint must not bind the other spelling to the same cell.
  let role := Frame.Family.roleKey
  let shared := names.filter fun n =>
    required.get.any (fun k => role k == role n) ||
      names.any (fun k => k != n && role k == role n)
  let settled := if shared.isEmpty then [] else call.operands.filterMap fun p =>
    if !omitted p && !p.input.captured && shared.any (fun k => role k == role (operandText p))
    then some p.key else none
  return picks.map fun chosen => {holes := mandatory,exact := chosen.toArray,settled}

/-- An unclaimed hole in a nested default reads the row even if a local
    input owns the same spelling in the explicit operands of this call. -/
private def inheritedColumns (b : Review) (templates : Thunk Source.FamilyMap)
    (available : Std.HashSet Origin) (call : NestedUse) (site : Option TemplateDeclarations.Scope)
    (inputs : Captured) (groups : Array (Array String)) : Keys := Id.run do
  let some scope := site | return {}
  let some picks := scope.inherited? | return {}
  unless groups.any (fun keys => keys.any fun name => (input? inputs (marker name)).isSome) do return {}
  let keys := (picks (groups.flatMap id)).toList.map Prod.fst
  if keys.isEmpty then return {}
  let implicit_ := (inputRequirements b templates available call none true).finish []
  let start := scope.loops.foldl (fun n loop => n + loop.names.size) 0
  let mut names : Keys := {}
  for key in keys do
    if implicit_.any (·.contains key) && !names.contains key then
      names := names.insert key (marker (toString (start + names.size)))
  return names

private structure WorkerOffer where
  scope : OperandScope
  /-- An open callback, or none at the assignment that consumes the heading. -/
  target? : Option String
  word : String

/-- Supplied headings can contain a synthetic worker name before
    the parameter list. Only the final issued row has an EOF token. -/
private def headingRoles (ts : Array Token) : List Token :=
  let first := if ts[2]?.any (·.text == "(") then 3 else 2
  (Frame.Logical.workerDefaults ts first).reverse

private inductive WorkerInput
  | named (slot : Nat) (column : String) (label? : Option Nat)
  | omitted (first last : Nat)
  deriving BEq

/-- Bind the heading with the selecting call's columns. Distinct
    suppliers can issue the same role name in different rows. -/
private def workerBindings? (path : CallPath) (step : CallStep) (word : String)
    (keys : List String) (projection? : Option IssuedCall) (receiving : Bool)
    (picked? : Option String := none) : Option (WorkerBindings × List Nat × List WorkerInput) := do
  guard (receiving || path.closed || projection?.isSome)
  let call ← projection? <|> path.call?.get.map (·.withConstants path.root)
  let headers ← if step.columns.isEmpty then some call.headers else (call.rows step.columns #[]).toOption
  let pad := call.pad ++ String.mk (List.replicate (2*step.columns.length) ' ')
  let heading ← workerHeading? call step.line word pad
  let rows := headers.push heading
  let marked := fun (text : String) => text.contains '{' &&
    !path.used.all fun k => (text.splitOn (marker (Frame.Family.roleKey k))).tail.isEmpty
  let column := fun (row : Frame.ExpandedRow) =>
    Frame.FamilyDirective.control? row.text.toSubstring.trimLeft == some "for"
  let header? := fun source => do
    let ts ← (lex path.root.file source 1).toOption
    (Frame.FamilyDirective.loopInput path.root.file (Frame.rowTemplate ts)).toOption
  let binder? := fun (row : Frame.ExpandedRow) => header? (renderedPattern row.text.trimLeft)
  -- Bind the cells of a literal list even under a caller's condition.
  -- A later public label may rename an earlier ordinal. An outer
  -- field can supply a hole in a subsequent list.
  let slot? := fun name =>
    let key := Frame.Family.roleKey name
    path.root.parameters.findIdx? (fun p => !p.input.captured && Frame.Family.roleKey p.key == key)
  let columns? : Option (List Nat × List WorkerInput) :=
    if path.closed then some ([],[]) else if marked heading.text || receiving && headers.isEmpty then none else Id.run do
      let mut labels := []
      let mut choices : List WorkerInput := []
      for i in [:headers.size] do
        let row := headers[i]!
        unless marked row.text && column row do continue
        let some (b,c) := binder? row | return none
        if c.tokenAt.text != "[" then return none
        unless b.names.any marked do continue
        if heading.text.contains '{' || b.index?.any marked ||
            !b.tuple && c.tokens[c.pos+1]?.any (·.text == "(") then return none
        -- A public label can also bind the heading itself or a later
        -- bare word. Keep those alternatives open without a public cell.
        unless headers.any (fun r => column r && marked r.text) (i+1) do return none
        -- Keep protection on each later cell. A literal hole can
        -- also share its selected name with a caller-supplied cell.
        let mut cells := #[]
        let mut slots := []
        for j in [i+1:headers.size] do
          unless column headers[j]! do continue
          let some (_,input) := header? headers[j]!.text.trimLeft | continue
          if input.tokenAt.text != "[" then continue
          for t in input.tokens.extract (input.pos+1) input.tokens.size do
            if marked t.text then
              if let some k := slot? (renderedPattern t.text) then slots := k :: slots
            else if Identifier.valid (Frame.Family.roleKey t.text) then cells := cells.push t.text
        slots := slots.eraseDups
        for label in b.fields do
          unless marked label do continue
          let some slot := slot? label | return none
          labels := slot :: labels
          for cell in cells do
            let name := Frame.Family.unbraced cell
            choices := .named slot name none :: choices
            if cell.front == '{' then
              for k in slots do choices := .named k cell (some slot) :: choices
      return some (labels,choices)
  let complete := columns?.isSome
  let compact := if path.multiple || !step.columns.isEmpty then headers.size else 0
  let (sites,bound,choices,_) ← (issuedSpelling path.root.file rows compact
    (guarded? := if receiving && path.closed then none else some path.root) (picked? := picked?)).toOption
  -- Follow only the leading defaults. Later components can still
  -- vary, and repeated occurrences of one input must agree.
  let defaults := Thunk.mk fun _ =>
    let initial := (([] : List (String × String × Nat)), ({} : Keys))
    (path.root.parameters.toList.zipIdx.foldl (init := initial) fun (ds,slots) (p,j) =>
      let name := marker (Frame.Family.roleKey p.key)
      let ds := p.default?.elim ds fun word =>
        if word.front == '{' && (input? slots (leadingName word)).isNone then ds
        else (name,renderedPattern (Frame.Substitution.text word slots),j) :: ds
      (ds,slots.insert p.key name)).1
  -- A supplied cell can name a local hole filled by an earlier row.
  let aliases := Thunk.mk fun _ => headers.toList.flatMap fun row =>
    if !row.text.contains '{' || !column row then [] else
    (binder? row).elim [] fun (b,_) => b.names.toList.filter Frame.Family.bracedName
  let (labels,columns) := columns?.getD ([],[])
  let mut pending := columns
  let mut roles := []
  let mut stop := 0
  for i in [:bound.size] do
    if i < stop || bound[i]!.text != "fn" then continue
    stop := i+1
    for j in [stop:bound.size] do
      if bound[j]!.text == "<dedent>" then break
      stop := j+1
    -- A supplied mode or annotation can change the number of slots.
    -- Read the names that the complete, issued heading binds.
    let heading := bound.extract i stop
    -- A symbolic argument is one component even when the quote
    -- protecting it has no authored private spelling.
    let heading := if !receiving || projection?.isNone then heading else heading.map fun t =>
      if t.text.front == '`' && marked t.text && !Frame.Template.suppliedQuote t then
        {t with role := .composed []}
      else t
    for value in headingRoles (Frame.rowTemplate heading) do
      for t in choices.getD (value.sourceLine,value.sourceColumn) [value] do
        let some origin := (Frame.ownerAt? sites t.toSite).bind (·.inputs?) | do
          let text := renderedPattern t.operandName.text
          -- A caller fragment can offer the name without declaring
          -- its type. The receiving worker then supplies that role.
          if receiving && projection?.isSome && marked text then
            roles := ({site := step.target,text} : Fixed) :: roles
          if !receiving && picked?.isNone && text.front == '{' then
            let lead := leadingName text
            if let some slot := slot? lead then
              for alias in aliases.get do pending := .named slot alias none :: pending
              if complete && path.optional then
                let (name,first) := defaults.get.foldl (init := (text,slot)) fun pair (key,value,j) =>
                  if leadingName pair.1 != key then pair else
                    (Frame.Substitution.text pair.1 (({} : Keys).insert key value),j)
                if name.front != '{' && name != text then
                  -- A copied input can itself name a column. Bind
                  -- those defaults together to identify the supplier.
                  if first < slot && !aliases.get.isEmpty then pending := .omitted first slot :: pending
                  else roles := ({site := path.root.definitionId,text := name} : Fixed) :: roles
          continue
        let name := Frame.Family.roleKey t.operandName.text
        if !complete && projection?.isSome && Frame.Family.bracedName name then continue
        unless Identifier.valid name true || name.contains '{' do continue
        roles := ({site := origin.definition,text := name} : Fixed) :: roles
  -- An earlier static word can survive a false heading arm.
  guard (stop != 0 || bound.all fun t => t.sourceLine != sites.size ||
    t.text matches "<indent>" | "<dedent>" | "<eof>" | "(" | ")")
  return ({operands := if complete then .ofList keys else {}, roles},labels,pending)

/-- Open alternatives can share the projection of a closed call. An
    additional consumer input can supply a column and needs open review. -/
private def relayedRoles (templates : Thunk Source.FamilyMap) (b : Review) (h : SuppliedHeading) (inputs : Captured) (ts : Array Token)
    (offer? : Option WorkerOffer) : StateM Reads WorkerBindings := do
  let some offer := offer? | return {}
  let some path := b.callPath? | return {}
  let o := offer.scope
  let receiving := offer.target?.isNone
  -- The first columns may belong to the public offer or its private helper.
  let owner := path.steps.head?.elim path.root.definitionId (·.target)
  unless (path.selected || receiving || !o.loops.isEmpty) && o.procedural &&
      owner == o.family.definitionId do return {}
  let keys := ((headingRoles ts).map selectorName).filter fun key =>
    (key.contains '{' || inputs.contains key || receiving && Identifier.valid (Frame.Family.roleKey key) true) &&
      !(input? o.links.get key).any (·.kind == .caller)
  if keys.isEmpty then return {}
  let word := if !receiving && o.family.definitionId == h.site then h.defaultKey?.getD h.text else offer.word
  let some columns := Scopes.columnLines? (o.sites.map (·.rows)) o.line o.loops true (conditions := o.line != 0) | return {}
  let step : CallStep := ⟨o.family.definitionId,o.line,columns⟩
  let key := (step :: path.steps,word,keys)
  if let some saved := (← get).workerCalls[key]? then return saved
  -- Keep each public syntax input as a hole. The binder can still
  -- select other columns and join the known parts of a role name.
  let root? := if path.closed then none else
    let base := if path.steps.isEmpty then path else CallPath.start path.root b.subject templates
    base.call?.get
  let project := fun (labels : List Nat) (choice? : Option WorkerInput) => root?.bind fun root =>
    let args := path.root.parameters.toList.zipIdx.map fun (p,i) =>
      if p.input.captured then p.key
      else if labels.contains i then Frame.Family.unbraced p.key
      else "`" ++ marker (Frame.Family.roleKey p.key) ++ "`"
    let args := match choice? with
      | none => args
      | some (.omitted first last) => args.take first ++ ".." :: args.drop (last+1)
      | some (.named slot actual label?) =>
        let quoted := "`" ++ actual ++ "`"
        let name := Frame.Family.unbraced actual
        let args := if let some label := label? then args.set label name else
          args.map fun arg => if arg == quoted then name else arg
        args.set slot actual
    (path.reinvoke root args).map (·.withConstants path.root)
  let some (picked,labels,pending) := workerBindings? path step word keys (project [] none) receiving | return {}
  -- A tuple binds all its fields together. Give each sibling a
  -- name while the selected column takes the offered spelling.
  let mut roles := picked.roles
  for choice in pending.eraseDups do
    let some issued := project labels (some choice) | continue
    let column? := if let .named _ name _ := choice then some name else none
    let some (other,_) := workerBindings? path step word keys (some issued) receiving column? | continue
    roles := other.roles ++ roles
  let picked := {picked with roles}
  let picked := if !receiving || !picked.operands.isEmpty then picked else
    let literal := keys.filter fun k => k.front != '{' && picked.roles.any fun r =>
      (choices (renderedPattern k) (fun _ => #[r.text])).contains r.text
    {picked with operands := .ofList literal}
  modify fun r => {r with workerCalls := r.workerCalls.insert key picked}
  return picked

/-- A syntax default or nested call may supply an entire local heading.
    Its private types and signatures belong to the issuing file. -/
private def reviewWorkerValue (templates : Thunk Source.FamilyMap) (b : Review)
    (scope : Source.InputTemplates) (arg : Fixed) (offer? : Option WorkerOffer := none) : StateM Reads Unit := do
  let some head := arg.worker? | return
  if let some offer := offer? then
    let o := offer.scope
    let sites := o.sites.get
    unless sites.active o.line do return
  let (site,text,earlier) := (head.site,head.text,head.earlier)
  let some owner := (templates.get.getD site.1 {}).values.find? (·.definitionId == site) | return
  let .ok ts := lex owner.file text owner.firstLine | return
  let ts := Frame.rowTemplate ts
  let inputs : Captured := .ofList <| earlier.filterMap fun (k,v) =>
    if owner.parameters.any (fun p => p.input.captured && p.key == k) then none else
    some (k,v.map fun t => {toBinding := t})
  let cells : Captured := .ofList <| head.cells.map fun (k,v) => (k,v.map fun t => {toBinding := t})
  let operand? := (offer?.map (·.scope)).filter (fun o => o.procedural && !o.loops.isEmpty && o.family.definitionId == site)
  let inputs := if head.defaulted then inputs else inputs.fold (init := inputs) fun acc k value =>
    if k.front == '`' && (cells.contains k || operand?.any (fun o => o.loops.any (·.names.contains k))) then
      acc.insertIfNew (marker (Source.memberName k)) value
    else acc
  let prior := inputs
  let inputs := if !head.defaulted then inputs.insertMany cells.toList else
    cells.fold (init := inputs) fun env k v =>
      if k.front == '{' && (input? inputs k).isNone then env.insert k v
      else env
  let (text,inputs) := if !text.contains '`' then (text,inputs) else
    let part := Frame.Template.namePart (·.toSubstring.all Frame.Template.nameChar)
    let (_,pieces,slots,env) := Frame.DeclarationFamily.tokenSpan {path := owner.file,tokens := ts} (ts.size-1)
      (0,"",({} : Keys),inputs) fun (i,out,slots,env) t gap =>
        let out := if gap then out.push ' ' else out
        let joined := t.text.front == '`' &&
          (i > 0 && !gap && part ts[i-1]! || Frame.Template.adjacent ts i && part ts[i+1]!)
        if !joined then (i+1,out ++ t.text,slots,env) else
        let key := Source.memberName t.text
        -- A joined quote with its own column keeps that slot. The
        -- bare input can still supply a separate part of this heading.
        let loops := if head.defaulted || prior.contains t.text then [] else operand?.elim [] (·.loops)
        let column := offeredKey loops t.text
        if (column == t.text || !prior.contains key) && loops.any (·.names.contains column) then
          let slot := marker column
          (i+1,out ++ slot,slots.insert t.text slot,env)
        else
        let supplier? := prior[t.text]? <|> inputs[t.text]? <|> inputs[key]?
        match supplier? with
        | none => (i+1,out ++ t.text,slots,env)
        | some a =>
          let shared := inputs.contains t.text && !inputs.contains (marker t.text) &&
            (head.defaulted || !prior.contains t.text || !cells.contains t.text)
          let slot := if shared then marker t.text else (slots[t.text]?).getD (marker (toString env.size))
          (i+1,out ++ slot,slots.insert t.text slot,if shared then env else env.insert slot a)
    if slots.isEmpty then (text,inputs) else (pieces,env)
  let (earlier,heading) := if text == head.text then (prior,ts) else
    let roles := prior.insertMany ((inputs.filter fun k _ => !cells.contains k && !prior.contains k).toList)
    (roles,(lex owner.file text owner.firstLine).toOption.elim ts Frame.rowTemplate)
  let arms := operand?.elim {} workerArms
  if arms.values.any (·.isEmpty) then return
  let issued := Thunk.mk fun _ => operand?.elim {} (fun o => (issuedWorkerRoles arms o head prior ts).getD {})
  let selected ← relayedRoles templates b head prior heading offer?
  -- The receiving declaration is known even when a caller still
  -- supplies the list that selects the worker's roles.
  let receiver? := (offer?.filter (·.target?.isNone)).map (·.scope.family.definitionId)
  workerSettings owner b (.pure earlier) heading false none
    (operand?.elim (.pure {}) (·.sites)) (operand?.elim 0 (·.line))
    (some (cells,head.defaulted)) (operand?.elim (.pure {}) (·.links)) issued
    (operand?.elim (fun _ => none) (fun o => offeredWorkerRoles arms o head prior ts))
    {selected with receiver?} arms
  let (text,inputs) := if head.defaulted || cells.isEmpty then (text,inputs) else
    -- Keep a bare annotation and a hole distinct even in a heading with both.
    let (env,marks) := inputs.fold (init := (inputs,({} : Keys))) fun (env,marks) k v =>
      let key := Frame.Family.unbraced k
      if !(k.front == '{' && inputs.contains key || inputs.contains ("`" ++ key ++ "`")) then (env,marks) else
      let slot := marker (toString marks.size)
      ((env.erase k).insert slot v, marks.insert k slot)
    (if marks.isEmpty then text else substitute text marks,env)
  let uses := readSignatures owner scope inputs (.pure []) text 1 (.pure ts) (ts.extract 0 2) ts
  let refs := Thunk.mk fun _ =>
    let (name,types) := patternTypes text {}
    headingTypes owner b (Thunk.mk fun _ => markers inputs) inputs none (fun _ => false) ⟨text,.pure text⟩ name types
  modify fun r => {r with signatures := r.signatures ++ uses.getD #[], types := refs :: r.types}

private def OperandScope.roleSlots (o : OperandScope) :=
  Thunk.mk fun _ => (statementRows o.family o.local_ o.loops).map fun read => read [] []

private def operandRoles (b : Review) (site : Origin) (o? : Option OperandScope) (args : Captured)
    (key : String) (use : Captured → Fixed → StateM Reads Unit) : StateM Reads Unit := do
  if let some o := o? then
    let key := offeredKey o.loops key
    if o.procedural && rowReads o.loops key then
      return ← selectedRoles (slots := o.roleSlots) b site (.pure o.local_) o.loops key (o.sites.get.select o.line key) () fun _ => use
  if let some role := catalogName site args key then use args role

private def namedOperand (b : Review) (role : Fixed) : StateM Reads Unit := do
  if role.spelling?.any (·.caller) then return
  let site := role.site
  let scope := b.names site.1
  let name := Source.labelPath (renderedPattern role.text)
  if name.endsWith ")}" || name.back.isDigit && name.contains '{' ||
      role.openWord && name.front == '{' then
    let keys := choices name fun _ =>
      scope.codes.keys.toArray ++ scope.tables.keys.toArray ++ scope.nominals.keys.toArray
    for k in keys do modify fun r => {r with alternateNames := (site,k) :: r.alternateNames}
  else if scope.codes.contains name || scope.tables.contains name || scope.nominals.contains name then
    modify fun r => {r with alternateNames := (site,name) :: r.alternateNames}
  let procedures := scope.procedures
  if procedures.isEmpty then return
  let key := renderedPattern (Source.labelPath (Source.Targets.name role.text))
  let candidates := choices key fun _ => procedures.keys.toArray
  for k in candidates.qsort (· < ·) do
    if procedures.contains k then modify fun r => {r with workers := r.workers.push (site.1,k)}

/-- A caller can select a worker role from any column of a
    supplied list, table or code family. -/
private def collectionRoles (b : Review) (args : Captured) (value : Fixed) (operand? : Option OperandScope := none) : StateM Reads Unit := do
  let site := value.site
  let use := fun role => do
    recordRole b role
    namedOperand b role
  if value.text.front == '[' && value.text.back == ']' then
    let tokens := Frame.rowTemplate (codeTokens site ((value.text.drop 1).dropRight 1))
    let .ok (rows,_) := Pass.finish (Frame.Family.tableLine Frame.DeclarationFamily.textual) {path := site.1,tokens} | return
    for (_,row) in rows do
      for key in row do
        operandRoles b site operand? args key fun _ role => use role
  else
    if (b.names site.1).procedures.isEmpty then
      let some defaults := b.roles.get[site]? | return
      let .ok roles := defaults.get | return
      if roles.named.isEmpty && roles.defaultType.isNone then return
    let codes := b.books site.1
    for name in catalogNames b {} value (fun v => v.codes.keys.toArray ++ v.tables.keys.toArray) do
      if let some (.table t) := codes.namedRows? name then
        for row in t.rows do
          for key in row do use {site,text := key}
      if let some group := codes.group? name then
        for (key,_) in group.members do use {site,text := key}

private def reviewOffers (templates : Thunk Source.FamilyMap) (b : Review) (assembly : Bool)
    (o : OperandScope) (target : String) (names : List String) : StateM Reads (List Selection) := do
  -- Fragment lookup precedes statement selection. The caller
  -- can use an operand as a target at this same phase.
  let f := o.family
  let rows := if o.dispatch.isEmpty then #[o.early] else
    (workerRows b f.definitionId (.pure o.early) o.route.get o.dispatch).map Prod.fst
  let workers := if o.procedural && o.dispatch.isEmpty then #[o.local_] else rows
  let receive := fun (args : Captured) (word : String) (role : Fixed) => do
    if role.worker?.isSome then reviewWorkerValue templates b (b.inputs?.getD {}) role (some ⟨o,some target,word⟩)
    else
      recordRole b role
      collectionRoles b args role
  -- The same selected cell can supply a worker input and a declaration.
  let slots := o.roleSlots
  let select := fun (targets : Array Fixed) (key : String) (input target : Bool) =>
    selectedRoles (slots := slots) b f.definitionId (.pure o.local_) o.loops key (o.sites.get.select o.line key) targets fun acc args role => do
      if input then receive args key role
      return if target then acc.push role else acc
  let inScope := o.procedural && !o.loops.isEmpty
  let mut targets := #[]
  for args in workers do
    for name in names do
      let stem := Source.Targets.name name
      let simple := !assembly && name.front != '[' && !name.contains '(' && !name.contains ':'
      unless assembly || simple do
        if name.front == '[' then collectionRoles b args {site := f.definitionId,text := name} (some o)
        else if computedOffer name then
          if inScope && rowReads o.loops name then
            targets ← select targets name true true
          else if let some role := fixedArgument b f.definitionId args true name then
            receive args name role
            targets := targets.push role
          continue
        else if let some role := fixedArgument b f.definitionId args false name then receive args name role
      -- A specialization such as f<T> supplies the whole input and names f.
      for raw in (if simple && name != stem then [name,stem] else [stem]) do
        let key := if inScope then offeredKey o.loops raw else raw
        let input := simple && raw == name
        let picks := inScope && rowReads o.loops key
        let wrapped := input && raw.front != '{'
        if picks then targets ← select targets key input (raw == stem)
        -- An operand can keep its literal name or select a separate hole.
        if input && (!picks || wrapped && o.loops.any (·.names.contains key)) then
          if let some role := catalogName f.definitionId args raw then
            receive args raw role
            if role.openWord then targets := targets.push role
        if inScope && raw == name then
          let marked := marker key
          if marked != key && o.loops.any (·.names.contains marked) then targets ← select targets marked wrapped (raw == stem)
      if inScope && (o.loops.any (·.names.contains stem) || stem.contains '{' && rowReads o.loops stem) then continue
      if let some origin := (argument? args stem).bind (·.workerRole?) then
        let literal : Fixed := {site := origin.literal.1,text := origin.literal.2}
        let chosen : Fixed := {site := origin.chosen.1,text := origin.chosen.2}
        unless assembly do
          recordRole b literal
          recordRole b chosen
        if origin.alias then targets := targets.push literal
        targets := targets.push chosen
      for (site,key) in operandChoices f assembly (.pure args) name do targets := targets.push {site,text := key}
  -- Preserve first-use order after reviewing workers and their collections.
  for role in targets do namedOperand b role
  let issued := rows.toList.flatMap fun args => names.flatMap (operandChoices f assembly (.pure args))
  return issued.flatMap fun (site,key) => matchingFragments templates.get [] site key

private def callerWorkers? (b : Review) (templates : Thunk Source.FamilyMap)
    (lines : Array Nat) (columns : List Nat) : Option (List Fixed) := do
  let path ← b.callPath?
  let read := fun (args : List Fixed) (call : IssuedCall) => Id.run do
    let some (sites,ts,_) := rowsOn? b.issuedBooks path call lines false columns | return args
    let mut found := args
    for i in [1:ts.size] do
      unless ts[i]!.text == ":" && sites[ts[i]!.sourceLine-1]!.statement? == call.use.family.statement? do continue
      let some stop := Frame.Logical.typedInitializer? ts (i-1) | continue
      let annotation := (ts.extract (i+1) stop).map (·.operandName)
      let some arg := projectedType? path.root.file sites annotation | continue
      if arg.text.contains '{' then found := arg :: found
    return found
  callerColumns? path b.subject templates columns [] read (fun _ => false)

private def recordWorker (b : Review) (head? : Option (String × String))
    (arg : Fixed) : StateM Reads Unit := do
  let methods := head?.elim #[] fun (file,name) =>
    let keys := choices (renderedPattern (Source.labelPath name)) fun _ => (b.names file).protocols.keys.toArray
    (keys.qsort (· < ·)).map (file,·)
  let types := Thunk.mk fun _ => nominalMatches b.providers arg
  modify fun r => {r with methods := r.methods ++ methods,types := types :: r.types}

/-- A stored worker can inherit both exits from its single-method interface. -/
private def storedMethod (b : Review) (site : Origin) (inputs : Thunk Captured)
    (loops : List Frame.Family) (slots? : Option ColumnScope) (ty : String) : StateM Reads Unit := do
  -- Mark each supplied prefix before a column spells the rest of its
  -- name. The interface and its type arguments have independent origins.
  let ty := if !ty.contains '{' || inputs.get.isEmpty then ty else
    let ts := codeTokens site ty
    let tokens := ts.mapIdx fun i t =>
      let root := i == 0 || ["<",","].contains ts[i-1]!.text
      if root && ts[i+1]?.any (·.text == "{") && Frame.Template.adjacent ts i && inputs.get.contains t.text then
        {t with text := marker t.text} else t
    Frame.DeclarationFamily.tokenText {path := site.1,tokens} (tokens.size-1)
  let read := fun (args : Thunk Captured) term => (fixedArgument b site args.get true term).toList
  let args := match slots? with
    | none => fromLoops read inputs loops ty
    | some slots =>
      let (scope,terms) := selectedRows inputs.get loops (some slots) none [ty] (·.headD ty)
      terms.toList.flatMap (read (.pure scope))
  for arg in args do
    if let some head := arg.refs.head? then recordWorker b (some head) arg

private structure Region where
  env : Source.Headers.Scope := {}
  inputs : HelperInputs := {}
  /-- Named settings not yet requested together by an open slot. -/
  pending : List Nat := []
  sites : Std.HashMap String Nat := {}
  variableSlot : Bool := false
  modes : List Nat := []
  fallback? : Option Nat := none

private instance : Inhabited Region := ⟨{}⟩

private def Region.specific (r : Region) := r.modes ++ r.pending
private def Region.settings (r : Region) := r.fallback?.elim r.specific (· :: r.specific)

/-- A nested `places:` overrides the enclosing fallback. The named
    settings and arithmetic mode continue to apply independently. -/
private def Region.setDefaults (r : Region) (j : Nat) (openName : String → Bool) (defaults : Frame.PlaceTypes) : Region :=
  let next := {r with env.defaults := defaults}
  if defaults.defaultHere && !r.env.defaults.defaultHere then {next with fallback? := some j}
  else
    let sites := defaults.assigned.foldl (fun m p => m.insert p.name j) r.sites
    let variableSlot := r.variableSlot || defaults.assigned.any (fun p => openName p.name)
    {next with pending := j :: r.pending, sites, variableSlot}

private def Region.setting? (r : Region) (name : String) : Option Nat :=
  r.sites[name]? <|> r.fallback?.filter (fun _ => !r.env.defaults.named.contains name)

private def Region.fieldSetting? (r : Region) (retain : Nat → Bool)
    (ctx : Thunk Source.Headers.Context) (header : Written) :=
  r.fallback?.filter fun site => (retain site || header.source.contains '`') &&
    (defaultFields? ctx.get r.env.defaults header.text.get).any (·.inherits)

/-- A colon protects a literal place label. Explicit holes and
    signature roles can still supply a different name. -/
private def slotInputs (keys : Keys) (ts : Array Token) : Std.HashSet String := Id.run do
  let mut slots : Std.HashSet String := {}
  for i in [:ts.size] do
    let word := ts[i]!.text
    if word.contains '{' then
      slots := slots.insert (Source.memberName (Frame.Substitution.text word keys))
    else if keys.contains word && !(ts[0]!.text == "places" && ts[i+1]?.any (·.text == ":")) then
      slots := slots.insert (Source.memberName word)
  return slots

/-- An open selection requests all settings still in scope. -/
private def Region.usedSettings (r : Region) (variableSlot : String → Bool) (h : Frame.Logical.Header)
    (retain? : Option (Nat → Bool) := some (fun _ => true)) : Option (List Nat) := Id.run do
  let mut out : List Nat := []
  for slots in [h.declared,h.added] do
    for p in slots do
      let some name := p.typeRole? | continue
      if !r.sites.isEmpty && (r.variableSlot || variableSlot name) then return none
      let some retain := retain? | continue
      if let some site := r.setting? name then
        if out.head? != some site && retain site then out := site :: out
  return some out

/-- A supplied keyword can give the same words different roles.
    A record's derive clause, for example, can name logical inputs. -/
private def Region.headingSettings (r : Region) (path : String) (defaults : Frame.PlaceTypes)
    (p? : Option SelectedPattern) (variableSlot : String → Bool) (symbolic : Bool) (sample : Array Token) :
    Option (List Nat) := Id.run do
  if p?.any (·.inherits) then return none
  -- A signature admits both logical roles and explicit slot masks.
  let sample := if symbolic && sample[0]!.text == "fn" then
    sample.modify 0 (fun t => {t with text := "signature"}) else sample
  -- Arithmetic annotations cannot supply slot types.
  let start := Frame.Logical.argumentStart sample
  let mode := if Frame.Logical.progressAt sample start then start+3 else start
  let sample := if sample[mode]?.any (·.text == "[") then
    sample.modify (mode+1) (fun t => {t with text := "checked"}) else sample
  match Frame.Logical.parseTokens path none sample r.env.signatures defaults with
  | .ok h => return r.usedSettings variableSlot h
  | .error _ => return if p?.all (fun p => p.resolved == p.written) then none else some r.pending

private def forwardedResult? : Vive.Surface.Expr → Option String
  | .call name _ => if name.text.contains ' ' then none else some name.text
  | .propagate _ arg => forwardedResult? arg
  | .awaitTask .. => some "await"
  | _ => none

/-- A static initializer or finite column stays inside one operand.
    Keep its delimiters without expanding the private cells. -/
private def exitGroups? (ts : Array Token) : Option (Array Token) := Id.run do
  let mut start := 0
  let mut words := #[]
  for i in [1:ts.size] do
    if i ≤ start then continue
    if (Frame.elementClose? ts i).isNone &&
        !(ts[i-1]!.text == "[" && Vive.Surface.Column.selected ts (i-1)) then continue
    let some stop := Frame.elementEnd? ts (i-1) [] | return none
    words := (words ++ ts.extract start i).push (ts[i]!.toSite.token "0")
    start := stop
  return if start == 0 then none else some (words ++ ts.extract start ts.size)

private def exitTail (ts : Array Token) (i : Nat) :=
  Frame.DeclarationFamily.tokenText {path := "",tokens := ts,pos := i+1} (ts.size-1)

/-- A fragment can finish the enclosing function. Count written operands
    before the caller completes the row with defaults or expands a spread. -/
private def statementExit? (path : String) (ts : Array Token) (scope : ReturnScope)
    (i : Nat) (op : String) (supplied : Bool) : Option Json := do
  guard (supplied || op != "goto" && exitForms.contains op)
  if !supplied && (op matches "break" | "continue") then
    guard (!(scope.loop || scope.edit) && ts[i+1]?.any fun n => n.text matches ";" | "<eof>")
    return Json.mkObj [("loop",.str op)]
  if !supplied && op == "yield" then
    guard (!(scope.value || scope.edit))
    if ts[i+1]?.any (·.text == "fail") then return Json.mkObj [("edit",.str "fail")]
  let row := if supplied then scope.use (Json.mkObj [("command",.str op)])
    else if op == "yield" then Json.mkObj [("value",.str op)]
    else Json.mkObj [("exit",.str (if op == "return" then "ok" else "err"))]
  let parse : Vive.Surface.Parse (Array Vive.Surface.Expr) := do
    if (← Vive.Surface.peek).text matches ";" | "<eof>" then return #[]
    Parser.commaList Frame.resultOperand
  let tail := if i == 0 then ts else ts.extract i ts.size
  let exit := if Frame.Logical.Layout.Line.exitWord tail[0]!.text then tail else
    tail.modify 0 fun t => {t with text := "return"}
  let read := fun words => do
    let (xs,s) ← (Pass.finish parse {path,tokens := Frame.Logical.markedInputs words,pos := 1}).toOption
    guard (s.tokens[s.pos]?.any fun t => t.text matches ";" | "<eof>")
    return xs
  let some values := read exit <|> (exitGroups? exit).bind read
    | if supplied then none else return row.setObjVal! "pattern" (.str (exitTail ts i))
  let mut row := row.setObjVal! "operands" (toJson values.size)
  if values.size == 1 then
    if let some name := forwardedResult? values[0]! then row := row.setObjVal! "forward" (.str name)
  for k in [:values.size] do
    if let some spread := Frame.operandRange? values[k]! then
      let mode := if spread matches .fill _ then "fill" else "fields"
      row := row.setObjVal! "spread" (Json.mkObj [("position",toJson k),("mode",.str mode)])
  return row

private def statementBindings (f : Frame.DeclarationFamily) (links : Thunk Links) : Keys :=
  f.parameters.foldl (init := {}) fun names p =>
    if p.input.captured then names else
    let fixed? := (links.get[p.key]?.filter (!·.argument)).map (·.text)
    (fixed? <|> p.default?).elim names (names.insert p.key)

private def statementControls := "static" :: Frame.Logical.Layout.Line.controls

private def statementKeywords := statementControls ++ exitForms ++ ["or","try","then","on","edit","as"]

/-- A selector with no sampled rows can be a private range. The
    supplying operand distinguishes it from a caller-selected list. -/
private def callerColumn (links : Thunk Links) (l : Frame.Family) :=
  l.argument?.any fun input => !l.rows.isEmpty || (input? links.get input).all Link.argument

private def statementField? (loops : List Frame.Family) (key : String) :=
  columnMatch? key fun test => loops.findSome? fun l =>
    (l.names.findIdx? test).map (l,·)

private def statementColumn? (site? : Option TemplateDeclarations.Scope) (known : Thunk Captured) (keys : Thunk Keys)
    (key : String) : Option (List String) := do
  let key := if !key.contains '`' then key else
    (site?.bind fun site => statementField? site.loops key).elim key fun (l,i) => l.names[i]!
  if !key.contains '{' then
    let site ← site?
    let cells ← site.column? key
    if site.loops.tail.isEmpty && site.loops.head?.all (·.argument?.isNone) then return cells
  let values := match site? with
    | some site => (loopRows (symbolicColumns known site.loops) known site.loops key).2
    | none => if composed key then #[key] else #[]
  let possible := values.toList.flatMap fun value =>
    if !composed value then [value] else
    let forms := statementKeywords.toArray
    let names := choices (bindLiterals known.get value) fun _ => forms
    -- A name with no fixed part stays symbolic, including in operand positions.
    if names.size == forms.size then [value] else names.toList
  let picked := possible.filter (fun n => statementKeywords.contains n || composed n || (input? keys.get n).isSome)
  guard (!picked.isEmpty)
  return picked

private def statementWord (keys bindings : Thunk Keys)
    (column? : String → Option (List String)) (i : Nat) (t : Token) :=
  if let some values := column? t.text then
    -- A spelling such as r{tail} can introduce a loop or end a condition.
    let action? := if i == 0 then none else values.find? ("or" :: exitForms).contains
    let alias? := (values.findSome? (input? keys.get)).map fun k =>
      (bindings.get[k]?.filter exitForms.contains).getD k
    (action? <|> alias? <|> values.find? statementKeywords.contains).getD t.text
  else ((input? keys.get (selectorName t)).bind fun k => bindings.get[k]?).getD (Frame.Family.unbraced t.text)

@[noinline] private def transferUses (f : Frame.DeclarationFamily) (j : Nat) (scope : ReturnScope)
    (keys : Thunk Keys) (links : Thunk Links) (indented : Bool)
    (column? : String → Option (List String)) (unknown : Token → Bool)
    (ts resolved : Array Token) : List GuardCall := Id.run do
  let input := fun t => input? keys.get (selectorName t)
  let label? := fun (i : Nat) (kind : String) (used : List String) => do
    let token ← ts[i]?
    let arg ← input token
    let row := Json.mkObj [("label",.str arg),("use",.str kind)]
    return ({site := j,inputs := arg :: used,exit? := some row} : GuardCall)
  if ts[0]?.any (·.text.startsWith "{") && ts[1]?.any (·.text == ":") &&
      ts[2]?.any (·.text == "<eof>") then
    return (label? 0 "define" []).toList
  let head := resolved[0]!.text
  let start := if head == "on" then 2 else if head == "else" then 1 else 0
  let some first := ts[start]? | return []
  -- A dot can start an inferred constructor, including .Tag(...).
  if Frame.Logical.Layout.Line.word ts (start+1) "." &&
      !Frame.Logical.Layout.Line.word ts (start+2) "(" &&
      !Frame.Logical.Layout.Line.word ts (start+3) "(" then return []
  let tests? := column? first.text
  let mut i := start
  let conditional := resolved[start]!.text == "if" || tests?.any (·.contains "if")
  let mut symbolicTail := false
  if conditional || unknown first then
    let branch := resolved.extract start resolved.size
    let branch := if branch[0]!.text == "if" then branch else branch.modify 0 fun t => {t with text := "if"}
    -- With an indented body a bare input can be a call operand.
    let pos? := Frame.Logical.Layout.Line.transfer branch true indented <|>
      if indented then none else
        let names := branch.foldl (fun ns t => if composed t.text && unknown t then t.text :: ns else ns) keys.get.keys
        Frame.Logical.Conditional.boundary branch names
    if let some pos := pos? then
      if conditional then
        let separator := branch[pos]!.text == "then"
        i := start+pos+(if separator then 1 else 0)
        symbolicTail := !separator && unknown ts[i]! && ts[i+1]?.any (fun t => (input t).isSome)
      else
        let op := branch[pos]!.text
        symbolicTail := op == "then" || exitForms.contains op ||
          (statementExit? f.file branch scope pos op true).isSome
    else if conditional && !tests?.any (·.any exitForms.contains) && (indented || !unknown first) then return []
  let some token := ts[i]? | return []
  let names? := if i == start then tests? else column? token.text
  let inputs := if start != i && tests?.isSome then [first.text] else []
  let inputs := if names?.isSome then token.text :: inputs else inputs
  let emit := fun op supplied inputs =>
    if !supplied && op == "goto" then label? (i+1) "goto" inputs else
      (statementExit? f.file ts scope i op supplied).map fun row =>
        ({site := j,inputs,exit? := some row} : GuardCall)
  let supplied := fun (key : String) => Id.run do
    if let some arg := links.get[key]?.filter (!·.argument) then
      return (emit arg.text false (key :: inputs)).toList
    let holes := ts.any (·.text.contains '{') (i+1) &&
      (statementExit? f.file resolved scope i key true).isSome
    if symbolicTail || holes then
      -- A selected test, separator or operand can change the row.
      -- Retain its spelling instead of assuming an operand count.
      let tail := exitTail ts i
      let row := scope.use (Json.mkObj [("command",.str key),("pattern",.str tail)])
      return [{site := j,inputs := key :: tail :: inputs,exit? := some row}]
    return (emit key true (key :: inputs)).toList
  if let some names := names? then
    return names.eraseDups.flatMap fun n =>
      match input? keys.get n with
      | some key => supplied key
      | none => (emit n (composed n) inputs).toList
  if let some key := input token then return supplied key
  return (emit token.text false inputs).toList

private def rowTransfers (f : Frame.DeclarationFamily) (j : Nat) (scope : ReturnScope)
    (keys : Thunk Keys) (links : Thunk Links) (indented : Bool)
    (column? : String → Option (List String)) (unknown : Token → Bool)
    (ts resolved : Array Token) : List GuardCall := Id.run do
  -- A fragment can supply its caller's arms. A local worker or static
  -- operand can also own the first arrow of a statement.
  let arrow? := (Frame.Logical.Layout.Line.arrow resolved .arm).filter fun i => Id.run do
    let mut stop := 0
    for k in [:i] do
      if k < stop then continue
      match resolved[k]!.text with
      | ":=" | "=" => return false
      | "[" | "(" => stop := (Frame.elementEnd? resolved k []).getD resolved.size
      | _ => pure ()
    return stop < i
  let (ts,resolved) := arrow?.elim (ts,resolved) fun i =>
    (Frame.Logical.Layout.armBody ts i .arm,Frame.Logical.Layout.armBody resolved i .arm)
  let read := transferUses f j scope keys links indented column? unknown
  let recover := fun (pos : Nat) =>
    let before := fun (words : Array Token) => (words.extract 0 pos).push words.back!
    let after := fun (words : Array Token) => words.extract (pos+1) words.size
    read (after ts) (after resolved) ++ read (before ts) (before resolved)
  if let some pos := Frame.Logical.Layout.Line.recovery resolved false then return recover pos
  let plain := read ts resolved
  if indented || keys.get.isEmpty || !plain.isEmpty || resolved[0]!.text == "expand" then return plain
  if let some i := possibleRecovery? resolved (fun i => unknown ts[i]!) then return recover i
  if arrow?.isSome then return []
  -- In an arm such as `0 separator return n`, a caller may supply
  -- the arrow. The key parser determines where that input must occur.
  -- A literal key can start an arm supplied to the caller. Two
  -- operands of a named operation need more context to imply an exit.
  if !scope.arms && Frame.placeWord ts[0]!.text &&
      !resolved.any (fun t => exitForms.contains t.text) 1 then return []
  let pattern : Vive.Surface.Parse Unit := do
    discard (Frame.matchKeyExpression none)
    while (← Vive.Surface.accept "|") || (← Vive.Surface.accept ",") do
      discard (Frame.matchKeyExpression none)
  let .ok (_,c) := Pass.finish pattern {path := f.file,tokens := resolved} | return []
  unless ts[c.pos]?.any unknown do return []
  return read (Frame.Logical.Layout.armBody ts c.pos .arm)
    (Frame.Logical.Layout.armBody resolved c.pos .arm)

private def statementUses (f : Frame.DeclarationFamily) (ts : Array Token) (indented interpolated : Bool)
    (j : Nat) (site? : Option TemplateDeclarations.Scope) (scope : ReturnScope) (keys bindings : Thunk Keys)
    (links : Thunk Links) (known : Thunk Captured) : List GuardCall := Id.run do
  -- A literal call delegates its exits to the helper. A selected
  -- head or an 'or' clause can also consume the caller's exit.
  if site?.isNone && !interpolated && ts[0]!.text == "expand" && selectorName ts[0]! == "expand" &&
      !ts.any (fun t => t.text == "or" || t.text.contains '{') &&
      !f.parameters.any (fun p => !p.input.captured && (p.key == "expand" ||
        p.default? == some "or" || links.get[p.key]?.any (·.text == "or"))) then
    return []
  -- A fixed assignment can transfer only through a handler. Look
  -- for its two keywords before resolving every operand in the row.
  let assigned := ts[1]?.any (fun t => t.text == "=" || t.text == ":=") ||
    Frame.Logical.Layout.Line.word ts 2 "="
  if assigned && site?.isNone && !ts.any (·.text == "or") then
    let input := fun (i : Nat) => ts[i]!.text.contains '{' || (input? keys.get (selectorName ts[i]!)).isSome
    if (possibleRecovery? ts input).isNone then return []
  let column? := if site?.isNone && !interpolated then (fun _ => none)
    else statementColumn? site? known keys
  let word := statementWord keys bindings column?
  let unknown := fun (t : Token) =>
    if let some names := column? t.text then
      names.any fun n => composed n || (input? keys.get n).any (fun key => links.get[key]?.all (·.argument))
    else (input? keys.get (selectorName t)).any (!bindings.get.contains ·)
  -- The transfer and recovery readers use the same token positions.
  let resolved := if site?.isNone && !interpolated && bindings.get.isEmpty then ts else
    ts.mapIdx fun i t => {t with text := word i t}
  let read := rowTransfers f j scope keys links indented column?
  let exits := read unknown ts resolved
  if !exits.isEmpty || indented || bindings.get.isEmpty then return exits
  -- A public default helps locate the transfer, but an operator or
  -- control keyword in its place can hide a complete transfer. Read
  -- that row with the replaceable inputs open. Fixed helper bindings
  -- and selected columns keep their meaning.
  let optional := fun t => (input? keys.get (selectorName t)).any fun k =>
    bindings.get.contains k && links.get[k]?.all (·.argument) && (column? t.text).isNone
  let replaceable := fun t => unknown t || optional t
  unless ts.any optional do return []
  let open_ := ts.mapIdx fun i t =>
    if optional t then {t with text := Frame.Family.unbraced t.text} else resolved[i]!
  return read replaceable ts open_

/-- A generated table shadows the file table. Its individual fields
    also take precedence over same-named indexed code columns. -/
private def tableMembers (names : Source.LocalNames.Inventory) : Source.LocalNames.Members :=
  names.tables ++ names.tables.flatMap fun (name,public_,row) => Id.run do
    let words := Source.lineTokens (Source.RowHead.bare row.slice.trimLeft)
    unless words == ["table",name] do return #[]
    let .ok d := Source.NumericTables.header row.toRow ⟨row.number,words,none,1⟩ | return #[]
    let .ok fields := Source.NumericTables.declare {} d | return #[]
    return fields.keys.toArray.map fun field =>
      (name ++ "::" ++ field.drop (name.length + 1),public_,row)

/-- Share the continuation across a helper's alternative input rows. -/
@[nospecialize, noinline] private def visitChoices (rows : Array α) (init : β)
    (visit : α → β → HeaderScan (ForInStep β)) : HeaderScan β :=
  forIn rows init visit

private instance : ForIn HeaderScan (Array α) α := ⟨visitChoices⟩

/-- Finish one statement before advancing. Specializing the loop into
    the whole stateful visitor retains its continuations across sites. -/
private structure HeaderSites where
  size : Nat

@[nospecialize, noinline] private def visitHeaders (h : HeaderSites) (init : α)
    (visit : Nat → α → HeaderScan (ForInStep α)) : HeaderScan α :=
  forIn ([:h.size] : Std.Range) init visit

private instance : ForIn HeaderScan HeaderSites Nat := ⟨visitHeaders⟩

/-- Each iteration keeps its indentation pair, even when its guard
    omits the invocation. Bind the operands only on the surviving rows. -/
private def invocationColumn? (b : Review) (f : Frame.DeclarationFamily) (scopes : Thunk Scopes)
    (line : Nat) (loops : List Frame.Family) (target : NestedUse) (supplied : Bool) : Option (Nat × Frame.Family) := do
  -- A list and its sibling can come from a more distant tuple.
  -- An unrelated inner heading does not own their bindings.
  -- Word choices add columns without issuing loop headings. Locate
  -- the guard on the original heading, then narrow that column.
  let fixedList := b.callPath?.any (·.closed) &&
    target.operands.any (fun p => !omitted p && (operandText p).front == '[')
  let headers := if fixedList then (scopes.get.at? line).elim loops (·.loops) else loops
  let depth? := if fixedList then
    headers.findIdx? fun l => target.operands.any fun p => !omitted p && rowReads [l] (operandText p)
    else none
  let axis := depth?.getD 0
  let header ← headers[axis]?
  let depth ← if headers.length == loops.length then some axis else
    loops.findIdx? fun l => l.names == header.names && l.rows == header.rows
  let column ← loops[depth]?
  let reached ← reachedRows? b f scopes line (headers.set axis column) supplied (depth? := depth?)
  let cells := (column.rows.zip reached).filterMap fun (row,keep) => if keep then some row else none
  return (depth,{column with rows := cells})

set_option maxRecDepth 2048 in
private def scanHeaders (f : Frame.DeclarationFamily) (b : Review)
    (roles : Frame.PlaceTypes) (needed : Bool) (templates : Thunk Source.FamilyMap)
    (available : Thunk (Std.HashSet Origin)) (passed? : Option Passed) (outer? : Option Projection)
    (follow : (g : Frame.DeclarationFamily) → Passed → Option Projection → g.definitionId ∈ available.get → HeaderScan (Option Scopes)) :
    HeaderScan (Option Scopes) := do
  if f.signature?.isSome then return none
  if f.assembly then
    if let some ready := (← get).clauses[f.definitionId]? then
      if passed?.isNone then modify fun r => {r with scopes := ready.getD {}}
      return ready
    unless f.body.any (fun s => Frame.FamilyDirective.invokes s.toSubstring) do
      let test := f.body.any fun s => (Frame.FamilyDirective.control? s.toSubstring.trimLeft).any fun op =>
        op == "if" || op == "for"
      let selected := if !test then none else
        let inputs := fixedInputs f b (passed?.elim {} (·.arguments)) passed?.isSome
        some (scopedSelectors f b inputs (placeholders f) none).get
      let scopes? := (selected.map (·.guarded [])).filter Scopes.active
      if passed?.isNone then modify fun r => {r with scopes := scopes?.getD {}}
      -- Literal rows and counted loops are symbolic. Named collections
      -- can change shape with the caller. Resolve code values per call.
      let lexical := fun (g : TemplateDeclarations.Scope) =>
        g.dependency.isEmpty || g.dependency.front == '[' || g.dependency.startsWith ".."
      if selected.all (·.groups.all lexical) then
        modify fun r => {r with clauses := r.clauses.insert f.definitionId scopes?}
      return scopes?
  let scope := b.inputs?.getD {}
  let b := passed?.elim b fun args => {b with supplied := args.links, pending := args.pending, columnNames := .pure args.columnNames}
  let passed := passed?.elim {} (·.arguments)
  let links : Thunk Links := match passed? with
    | some args => .pure args.links
    | none => Thunk.mk fun _ => argumentLinks f
  let early? := passed?.bind (·.dispatch?)
  let groups := b.inputs?.isSome && (!passed.isEmpty || !(scope.imports.definitions.getD f.file {}).isEmpty)
  let annotated := f.body.any (·.contains ':') || f.parameters.any (fun p => p.default?.any (·.contains ':'))
  let mut owner := if needed && annotated then b.providers f.file else {}
  -- Without defaults, a literal annotation must contain the first letter
  -- of a defining name. Avoid lexing unrelated template bodies.
  if !owner.isEmpty && !f.parameters.any (·.default?.isSome) then
    let initials := (owner.bindings.keys.map (·.front)).eraseDups
    unless f.body.any (fun row => initials.any row.contains ||
        (f.statements && Frame.FamilyDirective.starts row.toSubstring.trimLeft "static")) do owner := {}
  let typed := !owner.isEmpty || !(b.names f.file).protocols.isEmpty || passed.values.any fun v => v.any fun a =>
    !(b.names a.site.1).protocols.isEmpty ||
    needed && (!(b.providers a.site.1).isEmpty || a.refs?.any (·.any fun (file,_) => !(b.providers file).isEmpty))
  let inherited := passed?.elim ({caller := f.statements} : ReturnScope) (·.target)
  let plan? := passed?.elim b.plan? (·.plan?)
  let inherited := {inherited with ordered := plan?.isSome}
  let projecting := inherited.caller || inherited.worker?.isSome
  let transfer := (transferRows f).get
  let candidate := fun (row : Substring) =>
    let row := row.trimLeft
    let starts := Frame.FamilyDirective.starts row
    starts "expand" || (!f.statements && (Source.Bodies.isPlaceDeclaration row ||
      Source.Bodies.isSignatureDeclaration row || ["pub","fn","proc","asm","arithmetic","static"].any starts || deferredHead row ||
      (headerForm? f {} (kindWord row) (headerForms ++ #["pub","asm","method","static","table","places"] ++ productForms)).isSome))
  let products := !f.statements && f.body.any fun s => dataHead s.toSubstring.trimLeft
  -- Capture types see all syntax inputs, including those fixed by a nested call.
  let known := Thunk.mk fun _ => fixedInputs f b passed passed?.isSome (passed?.elim {} (·.slots)) outer?.isSome
  -- A value or place named Lane does not change the meaning of n:Lane.
  let typeInputs := Core.deferredIndex fun _ => inputBindings f b passed links known passed?.isSome
  if !inherited.inactive && needed && f.statements then
    let annotations := f.parameters.toList.filterMap fun p => match p.input with
      | .capture (.value (some ty)) => some ty.val
      | _ => none
    unless annotations.isEmpty do
      let args := Thunk.mk fun _ =>
        let issued := Core.deferredIndex fun _ => syntaxOperands f b known passed
        annotations.flatMap (annotationTypes f b typeInputs issued passed?.isSome)
      modify fun r => {r with types := args :: r.types}
  let settings := f.statements && !(roles.named.isEmpty && roles.defaultType.isNone)
  unless plan?.isSome || f.assembly || groups || typed || settings || products || f.body.any (fun s =>
      layoutSlot b s || candidate s.toSubstring || projecting && f.statements && outer?.isNone && transfer s.toSubstring) do return none
  -- A caller can override a public default. A nested invocation fixes omitted arguments.
  let local_ := known.get
  let links ← defaultOperands b f passed local_ links
  -- Assembly words can shadow inputs. Keep caller choices but use each
  -- clause's own spelling until its guards have resolved those local words.
  let lexical := if passed?.isNone then links else links.map fun values =>
    values.filterMap fun key a => if a.argument || a.tuple?.isSome then
      some ({text := key,kind := a.kind,static? := a.static?,tuple? := a.tuple?} : Link) else none
  let early? ← early?.mapM fun (args,route) => do
    return (args,(← defaultOperands b f passed args (.pure route) (some local_)).get)
  let identity := placeholders f
  let earlyInputs := early?.map fun pair => ({values := pair.1} : HelperInputs)
  let lexicalTargets := Thunk.mk fun _ =>
    let values := f.locals.keys.foldl (init := early?.elim local_ (·.1)) fun inputs k =>
      inputs.insert k (some {site := f.definitionId,text := Source.memberName k})
    ({values} : HelperInputs)
  let delegates := outer?.isNone && fragmentContent f == .delegation
  let rowsOf := if outer?.isSome then {f with statements := false} else f
  let defs := templates.map fun definitions =>
    ({direct := definitions.getD f.file {}, definitions} : Frame.TemplateScope)
  -- Statement operands stay symbolic. Materialize scopes for a
  -- constrained call or a heading that reads the iteration bindings.
  let symbolic := rowsOf.statements && !f.assembly && (!delegates || plan?.isSome)
  let branches := symbolic && (passed?.isSome || f.locals.selected?.isSome ||
    f.body.any (fun s => Frame.FamilyDirective.starts s.toSubstring.trimLeft "static"))
  let owners := (← get).tuples
  let selectors := scopedSelectors rowsOf b local_ identity outer? defs (links? := some links) (tuples := owners)
  let received := links.map fun m => m.values.any (·.expression?.isSome) || selectedTypes local_
  let body : Thunk (Scopes × Array (Option Nat)) := Core.deferredIndex fun _ =>
    let identity := if passed?.isNone then identity else propertyScope f local_ links
    let s := (scopedSelectors rowsOf b local_ identity outer? defs true (some links) owners).get
    (s,workerMargins f s links)
  let places := body.map fun (s,m) => workerPlaces f s m
  let enabled := fun (j : Nat) => body.get.1.sites[j]?.all (fun k => body.get.2[k]!.isSome)
  let foreignRows := Thunk.mk fun _ => namedRows selectors.get
  let inputs : Thunk Keys := Thunk.mk fun _ => syntaxKeys f
  let callerKeys : Thunk Keys := links.map fun values =>
    f.parameters.foldl (init := {}) fun keys p =>
      if p.input.captured && !(p.input matches .capture .constant) then keys else
      (values[p.key]?).elim keys fun a =>
        -- The issued operand can include a public part through a private default.
        if a.argument || b.callPath?.any (·.supplied p.key) then inputSpellings keys p.key a.text else keys
  let bindings := Thunk.mk fun _ => statementBindings f links
  let workerKeys := Core.deferredIndex fun _ =>
    let names := if symbolic then f.names ++ f.locals.keys else f.names
    Std.HashSet.ofArray (names.map Frame.Family.roleKey)
  let columns := statementScopes f local_ selectors
  let selected : Scopes := if symbolic then {} else selectors.get
  let headerRows := Core.deferredIndex fun _ =>
    if rowsOf.statements && selectors.get.sites.isEmpty then
      (scopedSelectors {f with statements := false} b local_ identity outer?).get else selectors.get
  let sites : Thunk ColumnSites := Core.deferredIndex fun _ =>
    let columns := columnSources f.definitionId headerRows.get known.get links owners
    {columns with margins := Thunk.mk fun _ => workerMargins f columns.rows links passed?.isNone}
  let headerLoops := fun j => if j == 0 then [] else (headerRows.get.at? j).elim [] (·.loops)
  let mut nests : List (Nat × ReturnScope) := []
  let mut guards := []
  if needed && !selected.sites.isEmpty then owner := b.providers f.file
  let typed := typed || !owner.isEmpty
  let products := products || selected.products?.isSome
  let f := selected.declarations f
  -- A public input can override its default. Only an omitted actual follows the copy.
  let copies := if passed?.isSome then links else .pure {}
  let methods := selectorSlots f typeInputs copies headerRows
  let stored := fun j (term : String) =>
    storedMethod b f.definitionId typeInputs (headerLoops j) (if j == 0 then none else methods.get j) term
  let line := selected.line f identity
  let source := Thunk.mk fun _ => "\n".intercalate (f.body.mapIdx line).toList
  let inventory := Thunk.mk fun _ => Source.LocalNames.inventory source.get
  let hasTables := !f.statements && f.body.any fun s =>
    Source.RowHead.begins (Source.RowHead.bare s.toSubstring.trimLeft) ["table"] || Source.staticTable s.toSubstring.trimLeft
  let localNames := fun (members : Source.LocalNames.Inventory → Source.LocalNames.Members) names =>
    let mask := Core.deferredIndex fun _ =>
      let interface := fun s : String => Frame.Interface.starts s.toSubstring.trimLeft
      if f.statements || (!products && !hasTables && !f.body.any interface) || (members inventory.get).isEmpty then none
      else some (issuedNames f selected identity local_ inventory.get members names)
    fun (site : Nat) name => mask.get.any fun keys => keys[selected.sites[site]?.getD 0]!.contains name
  let issued := localNames (·.nominal) (Thunk.mk fun _ => owner.bindings.keys.toArray)
  if products then modify fun r => {r with localTypes? := some issued}
  -- The ordered sibling map already covers headings at the root.
  -- Only nested declarations need the loop and branch inventory.
  if products && selected.groups.any (fun g => g.body?.isNone && g.fields?.isNone) 1 then
    let codes := localNames (·.codes) (Thunk.mk fun _ => (b.names f.file).codes.keys.toArray)
    modify fun r => {r with localCodes? := some codes}
  if hasTables then
    let tables := localNames tableMembers (Thunk.mk fun _ => (b.names f.file).tables.keys.toArray)
    modify fun r => {r with localTables? := some tables}
  let rows := if products then Source.Rows.all source.get else #[]
  let ctx : Thunk Source.Headers.Context := Thunk.mk fun _ =>
    {file := some f.file, exportedOnly := false, locate := id, imported := b.books f.file}
  let issuer : Option (Array Selection) → Frame.IssuedSignatures := fun choices? =>
    {origin? := fun _ sibling => if sibling.isSome then none else some f.definitionId
     lookup? := fun _ name => do
      let a ← fixedSelection f local_ (selectorName name)
      -- A symbolic name can coincide with a private signature that no
      -- row uses. Keep the pattern instead of reporting its default.
      if let some choices := choices? then
        guard (choices.any fun u => u.file == a.site.1 && u.name == a.text)
      scope.signature? (some a.site) {name with text := a.text}}
  let defaults := {roles.enter with groups := scope.reader,issuer? := some (issuer none)}
  let mut regions : Array Region := #[{inputs := {values := local_},env := {defaults,arithmetic := f.arithmetic}}]
  let shadows? := placeShadows? f
  let private_ := Core.deferredIndex fun _ => privateWords f
  let mut wordSites : List (Nat × String) := []
  let mut callerRows : ExpressionRows := {}
  let mut listOffers : ListOffers := {}
  let mut iterations := f.locals.selected?.isSome
  let mut unread : Std.TreeSet Nat := {}
  let mut marked : Std.HashSet Nat := {}
  let mut typedPatterns : Std.HashMap Nat SelectedPattern := {}
  let mut workerHeads : Std.HashSet (Nat × String) := {}
  let mut workerLines := #[]
  let mut layoutLines := #[]
  let mut stop := 0
  let mut previous := ""
  for j in HeaderSites.mk f.body.size do
    let k := selected.sites[j]?.getD 0
    if k == regions.size then
      let parent := regions[selected.groups[k]!.parent]!
      regions := regions.push {parent with env.defaults := parent.env.defaults.enter}
    if j < stop then continue
    let words? := plan?.bind fun p => p.sites[j]!.map Prod.snd
    if branches && words?.isSome then
      guards := {site := j,inputs := [f.body[j]!]} :: guards
    let region := regions[k]!
    let env := region.env
    if !inherited.inactive && !f.assembly && layoutSlot b f.body[j]! then layoutLines := layoutLines.push j
    let local_ := shadows?.elim region.inputs.values fun shadow => shadow j region.inputs.values
    let group := selected.groups[k]?
    let fields? := group.bind (·.fields?)
    if fields?.isSome && !Frame.FamilyDirective.starts f.body[j]!.toSubstring.trimLeft "expand" then continue
    let bound := fun name => (group.elim identity.get (·.bindings)).contains name
    -- A loop can shadow an enclosing setting's type or protect its name.
    let inLoop := group.any (fun g => !g.loops.isEmpty)
    let retain : Nat → Bool := if inLoop then fun _ => true else marked.contains
    if let some row := rows[j]? then
      if Source.Rows.topLevel row.slice && dataHead row.slice && literalKind f.body[j]!.toSubstring.trimLeft bound then
        if Source.projectedCollection row.slice || (selected.columns? (j+1)).isSome then
          unread := unread.insert j
          continue
        if selected.symbolicFields f.body j then
          if env.defaults.defaultType.isSome then
            if let some p := defaultFields? ctx.get env.defaults (nominalSource f.body j).text.get then
              typedPatterns := typedPatterns.insert j p
              if p.inherits then unread := unread.insertMany region.settings
          unread := unread.insert j
          continue
        let .ok (next,entry) := ctx.get.plan env row | do
          unread := (unread.insert j).insertMany region.settings
          continue
        regions := regions.set! k {region with env := next}
        let header := nominalSource f.body j
        let refs : String × List String → List TypeSelection := fun (name,ts) =>
          headingTypes f b identity local_ group (issued j) header name
            (ts.map Frame.TypeNames.expandNotation)
        if Source.RowHead.begins (Source.RowHead.bare row.slice) ["frame"] then
          if let frame :: _ := next.frames.rev then
            let types := if !needed then [] else refs (frame.name,frame.fields.filterMap (·.type))
            modify fun r => {r with frames := r.frames.push (j,frame,header),types := .pure types :: r.types}
          continue
        let .group _ ds := entry | continue
        let fallback? := region.fieldSetting? retain ctx header
        if let some site := fallback? then unread := unread.insert site
        let types := if !needed then [] else if fallback?.isSome then refs (patternTypes header.text.get {})
          else ds.toList.flatMap (refs ∘ dataTypes)
        let ds := if !Source.codesHead row.slice then ds else
          ds.map (symbolicCells f.body (group.elim identity.get (·.bindings)).contains)
        modify fun r => {r with data := r.data ++ ds.map (·,header),types := .pure types :: r.types}
        continue
    let raw := f.body[j]!.toSubstring.drop (group.elim f.indent (·.indent))
    if (!nests.isEmpty || !wordSites.isEmpty) && Frame.FamilyBody.content f.body[j]! then
      let depth := Frame.FamilyBody.padding f.body[j]!
      nests := nests.dropWhile (fun x => depth ≤ x.1)
      wordSites := wordSites.dropWhile (fun (i,_) => depth < Frame.FamilyBody.padding f.body[i]!)
    if symbolic && !iterations then
      iterations := continuedHead raw.trimLeft inputs.get.contains
    let branch := branches || group.any (·.body?.isSome)
    if branch || !f.statements && !f.assembly then
      if let some op := TemplateDeclarations.control? raw.trimLeft then
        if op == "let" then
          if let (_, .ok ts) := f.selector j then
            if let .ok (key,c) := Frame.StaticWord.binder f.file (Frame.rowTemplate ts) 0 then
              if branch then wordSites := (j,key) :: wordSites
              else
                let end_ := Frame.StaticWord.lineEnd c.tokens c.tokens[0]!.line c.pos
                if let some (catalog,ordinal) := Frame.StaticWord.nameOf? (c.tokens.extract c.pos end_) then
                  let part : Option Fixed := do
                    guard (!bound catalog.text && ordinal.all (fun t => !bound t.text))
                    let (_,#[(text,_)],false) ← memberChoices f b local_ catalog ordinal catalog.toSite | none
                    return {site := f.definitionId,text,literal := true,emitted := true}
                  callerRows := {}
                  regions := regions.set! k {region with inputs := {values := local_.insert key part}}
        if branches then
          iterations := iterations || op == "for"
          stop := if op == "for" then (controlHeader f j inputs.get.contains).1
            else Frame.FamilyBody.groupEnd f.body j 0 true
          previous := ""
          continue
    let clause := Thunk.mk fun _ => Frame.FamilyBody.group f.body j symbolic
    -- Identical adjacent statements outside an ordered plan have
    -- the same requirements. Avoid rescanning their control words.
    if !previous.isEmpty && plan?.isNone && j == stop && previous == clause.get.2 then
      stop := clause.get.1
      continue
    let nestedAfter := fun last =>
      let next := Frame.FamilyBody.next f.body Frame.FamilyBody.content last
      f.body[next]?.any (fun row => Frame.FamilyBody.padding row > Frame.FamilyBody.padding f.body[j]!)
    let opens := symbolic && projecting && nestedAfter clause.get.1
    let command := symbolic && projecting && transfer clause.get.2.toSubstring
    unless groups || typed || command || opens || settings || candidate raw || (!f.statements && Source.Rows.topLevel raw &&
        group.any (fun g => !g.loops.isEmpty)) do continue
    if !f.statements && Source.Rows.topLevel raw && deferredHead raw then
      let settings := if Frame.Interface.starts raw || Source.Bodies.logicalHead raw then region.settings else []
      unread := (unread.insert j).insertMany settings
      unless groups || typed do continue
    let top := !f.statements && group.all (·.body?.isNone) && Source.Rows.topLevel raw
    -- A literal proc name followed by in already declares physical slots.
    if top && !groups then
      if let some proc := Source.RowHead.after? (Source.Headers.Head.read raw).worker "proc" then
        let tail := proc.dropWhile fun c => c.isAlphanum || c == '_'
        if (Source.RowHead.after? tail.trimLeft "in").isSome then
          unread := (unread.insert j).insertMany region.specific
          continue
    let (last,written) := clause.get
    previous := ""
    let interpolated := written.contains '{'
    let text := if !interpolated then written else
      "\n".intercalate ((f.body.extract j last).mapIdx fun i => line (j+i)).toList
    let writtenTerms := fun (_ : Unit) => words? <|> (lex f.file written (j+1)).toOption
    let some ts := if interpolated then (lex f.file text (j+1)).toOption else writtenTerms () | continue
    stop := last
    let expand := ts[0]?.any (·.text == "expand")
    let terms := fun _ : Unit => (writtenTerms ()).map Frame.rowTemplate
    let raw? := if expand && interpolated then terms () else none
    let original := if expand || !interpolated then .pure (raw?.getD ts)
      else Thunk.mk fun _ => (terms ()).getD ts
    let scope_ := nests.head?.elim inherited Prod.snd
    let site? := if iterations && (opens || command) then selectors.get.at? j else none
    -- A public collection can supply the command through any of its
    -- fields. The selector names the collection and the exit names
    -- the particular field that the statement reads.
    let fields := site?.elim [] fun site =>
      site.loops.flatMap fun l => if callerColumn links l then l.names.toList else []
    let commands := if fields.isEmpty then inputs else
      inputs.map fun args => fields.foldl (fun names k => names.insert k k) args
    let sources := if fields.isEmpty then links else
      links.map fun args => fields.foldl (fun names k => names.erase k) args
    let selection := opens && (literalIteration? original.get fun key => workerKeys.get.contains key).isSome
    if command then
      previous := written
      if Frame.Collection.bodyMarker f.body[j]! then
        if scope_.worker?.isSome || scope_.edit || scope_.loop || scope_.value then
          let kind := if scope_.worker?.isSome then "worker" else if scope_.edit then "edit"
            else if scope_.loop then "loop" else "value"
          let heading? := scope_.worker?.map Prod.fst
          let workerSite? := (scope_.worker?.filter (·.2.1 == f.definitionId)).map (·.2.2)
          let row := scope_.use <| Json.mkObj ([("body",.str kind)] ++ Json.opt "heading" heading?)
          guards := {site := j,inputs := [],exit? := some row,workerSite?} :: guards
      else if scope_.caller && !scope_.inactive && !selection then
        let exits := statementUses f original.get opens interpolated j site? {scope_ with worker? := none}
          commands bindings sources known
        if !exits.isEmpty && (!branches || enabled j) then guards := exits ++ guards
    let mut control := false
    if opens then
      let column? := statementColumn? site? known commands
      let keyword := statementWord commands bindings column? 0
      let head := original.get[0]!
      let first := keyword head
      -- A default loop keyword can be replaced by a match. Only an
      -- enclosing loop independent of that choice owns its transfers.
      let input := if (column? head.text).isSome then first else selectorName head
      let arms := first == "match" || (input? commands.get input).any (fun k => sources.get[k]?.all (·.argument))
      control := selection || statementControls.contains first || original.get[1]?.any (fun t => keyword t == "try")
      let depth := Frame.FamilyBody.padding f.body[j]!
      if first matches "for" | "while" | "repeat" then
        nests := (depth,{scope_ with loop := scope_.loop || !arms,arms}) :: nests
      else if first == "edit" && original.get.any (fun t => keyword t == "as") then
        -- Resident edits have local yields and loops but keep the
        -- enclosing function's return and refusal targets.
        nests := (depth,{scope_ with edit := true,value := false,loop := false}) :: nests
      else if Frame.Logical.Layout.Line.valueHeader ts then
        nests := (depth,{scope_ with value := true,arms := true}) :: nests
      else if arms || scope_.arms then
        nests := (depth,{scope_ with arms}) :: nests
    if command && !(typed || groups || opens || settings || expand) then continue
    let header : Written := ⟨written,Thunk.mk fun _ => headingText original.get⟩
    let select := fun name forms =>
      let loops := headerLoops j
      let read := fun (known : Thunk Captured) name => (headerForm? f known.get name forms loops).toList
      (fromLoops read (.pure local_) loops name).head?
    let choose := fun (i : Nat) forms => original.get[i]?.bind fun token => select (selectorName token) forms
    let slots := Core.deferredIndex fun _ => slotInputs (group.elim identity.get (·.bindings)) original.get
    let variableSlot := fun n => (interpolated || group.isSome || workerKeys.get.contains n) && slots.get.contains n
    let markedSetting := fun (spelling : Written) => Id.run do
      let keys := Thunk.mk fun _ => group.elim identity.get (·.bindings)
      if (memberPattern? spelling keys).isSome then return true
      -- Another input can normalize to the same constructor. Keep
      -- the one selected here, before the checked heading loses its origin.
      if spelling.source.contains '<' then
        let ts := original.get
        for n in [1:ts.size] do
          if ts[n]!.text == "<" && keys.get.contains ts[n-1]!.text then return true
      return false
    let selectedKind := top && !literalKind raw bound
    -- A colon can mark a setting or its first name. Longer groups
    -- can introduce a product unless the keyword or loop rules it out.
    let afterName := ts[2]?.any (·.text == ":")
    let selectedEdit := top && afterName && ts[1]!.text != "edit" &&
      (choose 0 #["signature"]).isSome && (choose 1 #["edit"]).isSome
    let supplied := selectedKind && original.get[0]?.any (fun t => t.text.contains '{' || bound t.text)
    if selectedEdit || supplied && (Frame.Logical.isDefaults ts || afterName ||
        ((choose 0 #["places"]).isSome && (choose 0 headerForms).isNone && (choose 0 productForms).isNone)) then
      let setting := fun kind (words : Array Token) =>
        let words := words.modify 0 fun t => {t with text := kind}
        if selectedEdit && kind == "signature" then words.modify 1 fun t => {t with text := "edit"} else words
      let read : String → Option (String × Frame.PlaceTypes) := fun kind => do
        guard ((choose 0 #[kind]).isSome)
        let parser := if kind == "places" then Frame.Logical.placeDefaults else Frame.Logical.signatureDefaults
        let (defaults,_) ← (Pass.finish (parser env.defaults) {path := f.file,tokens := setting kind ts}).toOption
        return (kind,defaults)
      if let some (kind,defaults) := read "signature" <|> read "places" then
        let text := headingText (setting kind original.get)
        typedPatterns := typedPatterns.insert j {resolved := text,written := header.text.get}
        if markedSetting ⟨text,.pure text⟩ then marked := marked.insert j
        regions := regions.set! k (region.setDefaults j variableSlot defaults)
        continue
    if !f.statements && Source.Bodies.isPlaceDeclaration raw then
      if markedSetting header then marked := marked.insert j
      if let .ok (defaults,_) := Pass.finish (Frame.Logical.placeDefaults env.defaults) {path := f.file,tokens := ts} then
        regions := regions.set! k (region.setDefaults j variableSlot defaults)
      else unread := unread.insert j
      continue
    if !f.statements then
      if let some mode := Frame.arithmeticMode? raw then
        regions := regions.set! k {region with env.arithmetic := mode,modes := j :: region.modes}
        continue
    if expand then
      let site := if iterations then selectors.get.at? j else group
      -- Keep the selected target and the author’s spelling of protected operands.
      let (ts,target?) := if let some raw := raw? then Id.run do
        let (target,extra) := Frame.Logical.signatureAt raw 1
        let args := raw.extract (2+extra) raw.size
        return (ts.extract 0 2 ++ args,some target)
      else (ts,none)
      if delegates && (ts[1]?.any (local_.contains ∘ Token.text) ||
          target?.any (local_.contains ∘ Token.text)) then modify fun r => {r with delegated := true}
      -- A row can supply the helper name, a count in an annotation
      -- or a value in a default, even through an intervening call.
      let loops := site.elim [] (·.forTerm (target?.elim "" (·.text)))
      -- A declaration or assembly selector runs before fragment dispatch.
      -- A procedure binds its statement columns after choosing helpers.
      let assembly := f.assembly || site.any (·.assembly)
      let procedural := outer?.isNone && fields?.isNone && !assembly && (f.statements || site.any (·.body?.isSome))
      -- Even in a dormant arm the helper must accept its arguments.
      -- Carry that arm through the call, including the shared report key.
      let excluded := fun (path : CallPath) => Id.run do
        unless path.selected && !path.closed && !loops.isEmpty do return false
        let s := selectors.get
        let s := {s with groups := s.sourceRows?.getD s.groups}
        let loops := (s.at? j).elim loops (·.loops)
        let some columns := Scopes.columnLines? (.pure s) j loops true (catalogs := true) | return false
        unless columns.any (fun i => Frame.FamilyDirective.control? f.body[i]!.toSubstring.trimLeft == some "if") do return false
        let some node := (path.marked?.getD path.call?).get | return false
        return excludedArm node path.root (s.inputColumns f j columns) j loops
      let scope_ := if procedural && (branches || site.isSome) &&
          (!sites.get.active j || b.callPath?.any excluded) then
        {scope_ with inactive := true} else scope_
      if procedural then previous := written
      let dispatch := if !procedural || loops.isEmpty then loops else if f.statements then [] else
        ((site.bind (·.body?)).bind selectors.get.at?).elim [] (·.loops)
      let scope := if procedural && f.statements && interpolated then lexicalTargets.get else earlyInputs.getD region.inputs
      let keys := scope.values
      let route := early?.elim links fun pair => .pure pair.2
      let parser := nestedUses templates.get f b scope route target? loops dispatch (← get).tuples j
        (assembly := assembly) (columnSources := sites) fun _ =>
          if branch then (selectors.get.at? j).elim [] (·.bindings.keys) else []
      let .ok ((owner?,caller?,targets),_) := Pass.finish parser {path := f.file,tokens := ts} | continue
      let depth := fun i => (selectors.get.at? i).elim 0 (·.loops.length)
      -- A later column shadows the same protected spelling. Only
      -- unbound default operands can receive a word across helpers.
      let protected_ := wordSites.filterMap fun (i,k) =>
        if Frame.Family.bracedName k &&
            !(loops.take (loops.length - depth i)).any (·.names.contains k) then some k else none
      let earlier := if !procedural || protected_.isEmpty then [] else
        targets.flatMap fun t =>
          let uses := (inputRequirements b templates available.get t none).finish []
          uses.flatten.eraseDups.filter protected_.contains
      let dynamic := !earlier.isEmpty || procedural && (!wordSites.isEmpty || interpolated && !private_.get.1.isEmpty) &&
        (caller?.any (·.suppliedRoot) || targets.any fun t => t.operands.any fun p =>
          !p.input.captured || omitted p || match p.input with
          | .capture (.value (some ty)) => ty.val.contains '{'
          | _ => false)
      let needs := if !dynamic then [] else earlier ++ targets.flatMap fun t => t.operands.flatMap fun p =>
        let defaults := if omitted p then [p.text] else []
        if let .capture (.value (some ty)) := p.input then ty.val :: defaults else defaults
      let (local_,loops,tags,openNames,ordinals) := if !dynamic then (local_,loops,[],[],{}) else
        let source? := if ts.any (·.text == "..") then none else some (" ".intercalate (written :: needs))
        operandWords f b depth private_.get (visibleLabels b callerKeys selectors) wordSites source? local_ loops
      unless openNames.isEmpty do
        if !needs.isEmpty then guards := {site := j,inputs := needs} :: guards
        modify fun r => {r with openNames := openNames.map (f.definitionId,·) ++ r.openNames}
      unless tags.isEmpty do modify fun r => {r with cells := constants tags ++ r.cells}
      let operands := owner?.getD ⟨f,j,keys,route,local_,links,inputs,loops,dispatch,procedural,sites,false⟩
      let (operands,defaults) := projectedOperands b operands (← get).tuples (openDefault := true)
      let rebound := !defaults.isEmpty
      let ⟨f,line,keys,route,local_,links,inputs,loops,dispatch,procedural,sites,_⟩ := operands
      let record (callee? : Option ExpansionTarget) (row : Json) (reads? : Option (List String)) (pos : Nat) (calls : List GuardCall) :
          StateM Reads (List GuardCall) := do
        let reads? := reads? <|> if plan?.isSome && passed?.isSome then some [] else none
        let nested := reads?.isSome && (passed?.isSome || selectors.get.sites[j]?.getD 0 != 0)
        unless nested do
          let row := stepUse plan? j row callee?
          modify fun r => {r with expansions := if pos == r.expansions.size then r.expansions.push row else
            r.expansions.insertIdx! pos row}
        return reads?.elim calls fun names => {site := j,callee?,inputs := names,row? := if nested then some row else none} :: calls
      let caller? := caller?.filter fun _ => !branch || !received.get || enabled j
      if let some call := caller? then
        let site := if loops.isEmpty then 0 else selectors.get.sites[j]!+1
        let (lists,next) := (retainedLists b (← get).tuples operands call.fragments assembly site).run listOffers
        listOffers := next
        unless scope_.inactive || call.fragments.isEmpty || (branch && passed?.isSome && !enabled j) do
          -- A forwarded list belongs to its author. Reading its completed
          -- spelling here could select a namesake in the relay.
          let read := fun (o : OperandScope) (names : List String) =>
            let words := if lists.isEmpty then names else
              names.filter fun name => ((input? o.route.get name).bind Link.tuple?).isNone
            if words.isEmpty then pure [] else reviewOffers templates b assembly o call.target words
          let direct ← read operands call.fragments
          let extra ← lists.mapM fun list => read list.owner list.words
          let offers := direct ++ extra.flatten
          unless offers.isEmpty do modify fun r => {r with offers := offers.reverse ++ r.offers}
        let operands? := if call.suppliedRoot then some call.operands else none
        let tuples := (← get).tuples
        let read := fun text =>
          if scope_.inactive then ({} : CatalogReads) else
          let view := (projectedOperands b operands tuples).1
          expressionReads f b view.local_ links inputs view.loops procedural text (operands? := operands?)
        let mut item : CatalogReads := {}
        if procedural && !loops.isEmpty && owner?.isNone && shadows?.isNone && !dynamic then
          let term := readTerms call.source (some call.operands) b.hasTypes.get
          let (value,next) := (readOnce selectors.get.sites[j]! term read call.suppliedRoot).run callerRows
          callerRows := next
          item := value
        else item := read call.source
        let alternatives := (← get).alternateNames
        unless alternatives.isEmpty do
          modify fun r => {r with alternateNames := []}
          for (site,key) in alternatives.eraseDups do
            let (cells,columns) := openSelections b site {} (.pure {}) (codeTokens site key) (.offer true)
            item := {item with direct := cells ++ item.direct,columnTypes := columns ++ item.columnTypes}
            if let some t := (b.names site.1).nominals[key]? then
              unless item.layouts.any (·.key == t) do item := {item with layouts := {key := t} :: item.layouts}
        if call.suppliedRoot && !b.headers.get.calls.byteLayouts.isEmpty then
          if let some path := b.callPath?.filter fun path => path.selected || !loops.isEmpty then
            if let some (columns,mixed,_) := Scopes.projection? selectors j loops true path.optional (path? := some path) then
              let cols := if mixed.isEmpty then columns else (mixed ++ columns).eraseDups.mergeSort (· <= ·)
              let rows? := fun (c : IssuedCall) => (c.rows cols #[j]).toOption
              if let some select := issuedLayouts? b path (!mixed.isEmpty) rows? then
                item := {item with layouts := select item.layouts}
        let layouts := lists.flatMap (·.layouts) ++ item.layouts
        unless layouts.isEmpty do modify fun r => {r with layouts := layouts.reverseAux r.layouts}
        let row := if lists.isEmpty then call.row else
          -- Equal expanded spellings can carry different bindings.
          let source := Frame.DeclarationFamily.tokenText call.operands (call.operands.tokens.size-1)
          let row := call.row.setObjVal! "source" (.str source)
          let supplied := lists.filterMap (·.row?)
          if supplied.isEmpty then row else row.setObjVal! "operandLists" (toJson supplied)
        let row := scope_.use (item.report row b.display)
        guards ← record none row (if branch then some call.names else none) (← get).expansions.size guards
      let rec review (target : NestedUse) (_found : target.family.definitionId ∈ available.get) (plan? : Option ColumnDemand)
          (pending : List String) : HeaderScan (List GuardCall) := do
        let group? := plan?.map (·.holes)
        let picked := plan?.elim #[] (·.exact)
        let settled := plan?.elim [] (·.settled)
        let hidden := plan?.elim {} (·.hidden)
        let b := if pending.isEmpty then b else {b with pending := pending ++ b.pending}
        let g := target.family
        let enclosing? := target.enclosing?
        let local_ := enclosing?.elim local_ (·.1)
        let keys := enclosing?.elim keys (·.1)
        let links := enclosing?.elim links fun p => .pure p.2
        let route := if enclosing?.isNone then route else links
        -- Different headers can select different spellings of the
        -- same role. A single heading cannot claim it twice.
        let assigned := if picked.isEmpty then none else group?.bind fun group =>
          site.bind fun scope => scope.matching? group false picked
        if !picked.isEmpty && assigned.isNone then return []
        let loops := if enclosing?.isSome then loops.take (loops.length-dispatch.length)
          else if let some fields := assigned then fields
          else if let some group := group? then site.elim loops (·.select group false hidden)
          else loops
        let b := if loops.isEmpty then b else
          let columnNames := Thunk.mk fun _ => loops.foldl (init := b.columnNames.get) fun cols loop =>
            loop.names.foldl (init := cols) fun cols key =>
              let name := marker key
              if !b.syntaxInput name then cols else
                ((input? b.supplied name).elim name fun v => marker v.text) :: cols
          {b with columnNames}
        let callPath? := if !procedural || !g.statements then none else
          b.callPath?.bind fun path =>
            -- A range forwards a public static slot even when no statement
            -- spells its name. Resolve the same role as the argument binder.
            let used := if !path.steps.isEmpty then path.used else
              target.operands.foldl (init := path.used) fun used arg =>
                if arg.supplied?.isNone || omitted arg then used else
                let key := Frame.DeclarationFamily.placeKey (Frame.Family.roleKey arg.key)
                let find := fun k => path.root.parameters.find? (·.key == k)
                match Frame.DeclarationFamily.supplied? find key with
                | some p => if p.input matches .capture .constant then used.insert p.key else used
                | none => used
            let inherited := path.defaultWords.filter fun (k,_) =>
              !earlier.contains k && !(selectors.get.at? j).any (fun g => g.loops.any (·.names.contains k))
            let defaultWords := earlier.foldr (fun k sources =>
              let input := (ordinals[k]?).bind fun (slot,labels) =>
                (input? callerKeys.get slot).map fun key => (key,labels)
              (k,input) :: sources) inherited
            let p := {path with used,defaultWords}
            let arguments := if wordSites.isEmpty && (loops.isEmpty || p.closed) then "" else written
            p.enter g.definitionId selectors j loops arguments (fun key => input? callerKeys.get key)
        -- Resolve ordinals for each enabled tuple. Equal sets of labels
        -- can still supply different values in a different order.
        let captured := fun (p : Operand) => !omitted p && match p.input with
          | .capture .constant | .capture (.value _) => true
          | _ => (operandText p).front == '[' && callPath?.any (fun path => path.closed && path.multiple)
        let iterated := f.statements && !loops.isEmpty
        let ordinal := iterated && target.operands.any fun p => !omitted p && nameApplication f.names.contains (operandText p)
        let prices : ColumnBindings := if ordinal then sites.get.bindings b line {} else {}
        let loops := prices.project loops
        let column? := if ordinal || iterated && target.operands.any captured then
          invocationColumn? b f selectors j loops target (!prices.words.isEmpty) else none
        if column?.any (·.2.rows.isEmpty) then return []
        let loops := column?.elim loops fun (depth,column) => loops.set depth column
        let fields ← sharedFields b callPath? target.operands
        let mut calls := []
        let mut bodies : BodyReads := {}
        -- A literal column passed straight from the public fragment
        -- to ordinary syntax formals already has exact operand slots.
        let straight := exactColumns loops && !written.contains '`' && b.callPath?.any (·.steps.isEmpty)
        let direct := straight && earlier.isEmpty && g.parameters.all fun p => p.default?.isNone && Identifier.valid p.key true
        let headings? := callPath?.filter fun path =>
          (g.parameters.any fun p => (p.input matches .capture (.value (some _))) || p.default?.isSome) &&
          (g.parameters.any fun p =>
            (path.selected && (path.closed || path.optional) && !p.input.captured) ||
              p.default?.any (fun text => text.contains '{' || text.contains '`' || spacedMember text ||
                path.selected && (Vive.Text.hasPair text ':' || !(mentions (placeholders g).get {} text).isEmpty)) ||
              match p.input with
              | .capture (.value (some ty)) => ty.val.contains '{' || ty.val.contains '`'
              | _ => false) &&
          !(straight && path.steps.head?.any (·.columns.length == 1) &&
            loops.any (target.literalInitializers f))
        let initializerChoices? ← match headings? with
          | none => pure none
          | some path => do
            let key := (path.root.definitionId,path.steps)
            if let some choices := (← get).initializers[key]? then pure (some choices) else
              let choices := Core.deferredIndex fun _ =>
                let books := b.issuedBooks
                let call? := if path.optional then path.call? else path.marked?.getD path.call?
                let issued := (issuedInitializers? books {path with call?}).getD {}
                let fixed? := if !path.optional then none else path.marked?.map fun node => Core.deferredIndex fun _ =>
                  ((issuedInitializers? books {path with call? := node}).getD {}).types
                offeredDefaults books path {issued with fixed?}
              modify fun r => {r with initializers := r.initializers.insert key choices}
              pure (some choices)
        -- Open alternatives share the same invocation of the closed column.
        let mut fieldChoices? := none
        if let some path := callPath? then
          if path.selected && !path.optional && !direct && fieldBody g then
            fieldChoices? := (← get).fieldCalls[path.steps]?
            if fieldChoices?.isNone then
              if let some fields := exclusiveFields? b.issuedBooks path g then
                modify fun r => {r with fieldCalls := r.fieldCalls.insert path.steps fields}
                fieldChoices? := some fields
        let initializerOnly := callPath?.all (·.closed) && initializerChoices?.any fun choices =>
          initializerBody g && (!choices.get.types.isEmpty || !choices.get.defaults.isEmpty)
        let precise := initializerOnly || fieldChoices?.isSome
        let exact := precise || loops.isEmpty || (!interpolated && exactColumns loops &&
          !target.operands.any (fun p => p.supplied?.isSome && !omitted p))
        let slots? := if exact || g.assembly || target.row?.isSome then none else
          -- Reissue slots for columns exposed by the callee and restored list bindings.
          if !hidden.isEmpty || rebound || enclosing?.isSome || owner?.isSome || dynamic || site.any (·.selected?.isSome) then statementRows f local_ loops else
          (columns.get[selectors.get.sites[j]!]?).bind Thunk.get
        let late := procedural && !g.assembly && !loops.isEmpty && !precise
        let nested := procedural && !g.assembly && (late || early?.isSome) &&
          g.body.any (fun s => Frame.FamilyDirective.invokes s.toSubstring)
        let ⟨members,columns,alternatives,components,lexicalNames,privateSlots⟩ :=
          if late then spellingSlots f target local_ route loops nested else {}
        let call := if members.isEmpty then target else {target with operands := target.operands ++ members}
        let all := if columns.isEmpty then call else {call with operands := call.operands ++ columns}
        let inherited := passed?.elim {} (·.slots)
        let names := Thunk.mk fun _ => syntaxKeys g
        -- An open input can give a column the spelling of a hole read
        -- by a helper. Select that hole from the same row as its inputs.
        let projected := outer?.isSome || fields?.isSome
        let free := if let some group := group? then
          (group.toList.map marker).filterMap fun name =>
            let k := hidden.getD name name
            if (input? names.get name).isNone && loops.any (·.names.contains k) then some k else none
          else if !late || !g.statements ||
            !loops.any (fun l => l.names.any (fun k => (input? route.get k).any (·.argument))) then [] else
          let reads := (inputRequirements b templates available.get target none).finish []
          reads.flatten.eraseDups.filter (fun k => (input? names.get k).isNone)
        let free := if earlier.isEmpty then free else (free ++ earlier).eraseDups
        let (choices_,joint,earlier) := if late then matchingColumns f local_ links inputs loops
          (Thunk.mk fun _ => relevantNames f loops call ++ free.map fun k => #[k])
          (fun words => (inputRequirements b templates available.get call (some words)).finish []) (some target)
          alternatives (outerSlots := inherited) else (#[[]],.pure [],[])
        let declared := local_
        let tuples := (← get).tuples
        -- Dispatch can reserve a future local name. An operand
        -- reads the current bindings and the places live on this row.
        let scopesOf := if owner?.isNone then selectors else sites.map (·.rows)
        let placesOf := if owner?.isNone then places else
          sites.map fun s => workerPlaces f s.rows s.margins.get
        let namesAt := operandTypes f b scopesOf inputs loops local_ target.operands line links route tuples placesOf
        let scope_ := if branch && (!namesAt.isEmpty || received.get) && !enabled j then
          {scope_ with inactive := true} else scope_
        let carried := if !late then {} else rowOperands local_ links loops target.operands nested
          (.mk fun _ => loopScopes selectors.get (selectors.get.sites[j]?.getD 0))
        let carried ← capturedPrices b callPath? target group?.isSome carried
        let prior? := passed?.bind (·.relay?)
        let operands? := if !late && prior?.isNone then none else callPath?.bind fun path =>
          issuedOperands path b templates f target loops inputs selectors links choices_ local_ carried prior? column?.isSome
        let relay? := operands?.bind Prod.fst
        let (readings,first?) ← (operands?.map Prod.snd).getD (pure (#[carried],none))
        let count := (← get).tuples.size
        let tuple? := if target.operands.any suppliedTuple then some count else none
        if tuple?.isSome then
          let owner : OperandScope := {family := f,line,early := keys,route,local_,links,inputs,loops,dispatch,procedural,sites}
          modify fun r => {r with tuples := r.tuples.push owner}
        let spellingPaths := memberPaths alternatives joint
        -- A caller can match either the component or the assembled name.
        let both := !columns.isEmpty && (columns.any (fun c => (route.get[c.key]?).any (·.argument)) ||
          target.operands.any (fun p => !omitted p && !p.input.captured && (input? route.get (operandText p)).any (·.argument)))
        if delegates && fragmentContent g == .members then modify fun r => {r with delegated := true}
        let name? := if target.varies then some target.name else none
        let siblings := if g.assembly then selected.catalogs f.body.size true
          else if fields?.isNone || outer?.isSome then [] else selected.catalogs j
        -- Project open slots beside the operands from the same row.
        -- An intervening call can hide a slot a later default reads.
        let holes := if (!g.statements && !projected) || loops.isEmpty then [] else
          let slots := (loops.flatMap (·.names.toList)).filter (·.front == '{') |>.eraseDups
          if nested || slots.isEmpty then slots else
          let open_ : Keys := .ofList ((slots.filter (fun k => (input? names.get k).isNone)).map fun k => (k,k))
          let used := target.operands.foldl (init := ({} : Std.HashSet String)) fun seen p =>
            if omitted p then mentions open_ seen p.text else
            let text := ((argument? declared (operandText p)).map (·.text)).getD ""
            if text.front == '[' || text.front == '{' && composed text then mentions open_ seen text else seen
          slots.filter used.contains
        let holes := if free.isEmpty then holes else (holes ++ free).eraseDups
        let sites := group?.elim sites fun group => sites.map (·.assign line group picked hidden)
        let (captures,retain) := if fieldChoices?.isSome then ([],false) else
          captureColumns sites inputs line f.definitionId target loops b declared choices_
        -- A later helper may read a selected name even if this call has no operands.
        let projectedSlots := projected && !holes.isEmpty && foreignRows.get
        let suppliedSlots := if projectedSlots then (holes ++ captures).eraseDups else captures
        -- A written tuple fixes the list, even when each cell can be a
        -- different public input. Keep their scope in the original loops.
        let rows := if !ordinal then loops else loops.map fun loop =>
          let tuple? := loop.argument?.bind fun k => (input? links.get k).bind Link.tuple?
          if tuple?.any (fun (i,s) => s.front == '[' && tuples[i]?.any (!·.inDefault)) then
            {loop with argument? := none} else loop
        let forward := Core.deferredIndex fun _ => sites.get.forward line suppliedSlots
        let aliases := if captures.isEmpty then {} else operandAliases captures inputs
        let renamed := if retain then aliases.filter (· != ·) else aliases
        -- Fixed collections keep the same input scope. Several names
        -- can select the same rows in that scope.
        let fixed := !alternatives.isEmpty && loops.all (fun l => l.argument?.isNone && !l.rows.isEmpty)
        let role := Frame.Family.roleKey
        -- Equal rows share all spelling paths when one requirement
        -- reads every member. Otherwise the selected roles matter.
        let together := if alternatives.isEmpty || choices_.size == 1 then [] else
          let roots := alternatives.map (role ·.1)
          joint.get.filter (fun names => roots.all names.contains)
        let mut provided : Std.HashSet (Array (List String) × Option (List Actual) × List String × Bool) := {}
        let mut relays : Std.HashSet UseId := {}
        let mut delivered : Std.HashSet (List (String × Option Spelling) × Option (List Actual)) := {}
        for pairs in choices_ do
          -- A supplied operand can select a different name, or an
          -- earlier declaration hidden by a later column of that name.
          let chosen := pairs.filter fun m => m.operand.front != '{' &&
            (m.operand.front == '`' || m.column == marker m.operand) &&
            !captures.contains m.operand && m.depth?.any (fun depth =>
              !captures.contains m.column || (loops.take (loops.length - depth - 1)).any fun l =>
                l.names.any fun k => role k == role m.column) &&
            target.operands.any (fun p => !omitted p && operandText p == m.operand)
          let forward := if chosen.isEmpty then forward else Core.deferredIndex fun _ =>
            forward.get ++ sites.get.forwardSelections line chosen
          let chosenOperands := chosen.map (·.operand)
          let captures := captures ++ chosenOperands
          let fixed := fixed && chosen.isEmpty
          let use? := pairedSlots loops slots? pairs earlier
          let (local_,rows) := operandRows local_ rows all use? (holes ++ captures)
          -- A nearer row gets the first chance to bind each name.
          -- Read all remaining open slots in the enclosing call's file.
          let local_ := inherited.fold (init := local_) fun args k value =>
            if (input? args k).isSome then args else args.insert k value
          let local_ := if prices.words.isEmpty then local_ else prices.restore local_
          let bindings := (lexicalInputs f loops (.pure local_)).1
          let issue := fun (home : Origin) (known : Captured) (names : Thunk Captured) =>
            if g.assembly || projected then fun text _ =>
              rowArgument b home known siblings text else fun text observed =>
              fixedArgument b home (syntaxBindings known names text) true text observed
                fun root => f.statements && f.locals.keys.contains root
          let supply := issue f.definitionId local_ bindings
          -- Only an interpolation or a separate operand can complete
          -- the previous word. A tuple of names needs no suffix plan.
          let joined := projected && target.operands.any fun p =>
            !omitted p && (operandText p).any fun c => c.isWhitespace || c == '{' || c == '`'
          let receivers : ProjectionInputs := if joined then projectionInputs f b else {}
          let interval := b.withIntervals f selectors j loops
          let read := fun (bindings : Thunk Captured) (typed : Bool) text =>
            let term := if !text.contains '`' then text else
              if typed || interval.interval?.isSome then reviewPieces f selectors.get j text
              else openColumnPieces loops text
            let (direct,values) := operandCodes interval f.definitionId bindings term
            let targets := receivers.targets text
            let extra := targets.flatMap fun term =>
              let choices := if loops.isEmpty then [] else sites.get.receivers j term
              offeredPrice b f.definitionId bindings term ++ (receiverPrices b f.definitionId term choices {}).2
            let inserted := !receivers.fixed.isEmpty && !(mentions receivers.fixed {} text).isEmpty ||
              !targets.isEmpty && !(receivers.defaults bindings.get).isEmpty
            let extra := if !inserted then extra else
              issuedOperand b f.definitionId bindings (rejoinedTokens text (codeTokens f.definitionId text) true).pop ++ extra
            let direct := direct && extra.isEmpty
            let values := extra ++ values
            if nameApplication bindings.get.contains text then
              let (chosen,members) := nameOperands f {b with supplied := links.get} bindings text defaults
              let chosen := if prices.labels.isEmpty then chosen else
                shownPrices (Frame.Substitution.text · prices.labels) chosen
              (false,chosen ++ values,members)
            else (direct,values,[])
          let project? : Option Projection := outer? <|> fields?.map fun fields =>
            {origin := f.definitionId,fields,inputs := local_.toList,siblings}
          -- A forwarded syntax operand can name the next helper and also
          -- supply a width in that helper. Each use sees its own phase.
          let before? := if nested then
            -- Matching a private column also fixes the name
            -- that this argument supplied to an earlier dispatch.
            let keys := pairs.foldl (init := keys) fun known ⟨column,operand,_,_⟩ =>
              if f.statements && !Frame.Family.bracedName column then known else
              if (input? keys column).isSome || !(input? route.get operand).any (·.argument) then known else
              let text := Frame.Family.roleKey column
              known.insert operand (some {site := f.definitionId,text,literal := true,spelling? := some {caller := true}})
            let (args,inputs,ids) := callInputs b f.definitionId g.definitionId route.get target.operands
              (fixedArgument b f.definitionId keys true · ·) (fun _ _ => (false,[],[])) (fun _ _ _ => []) (tuple? := tuple?) (marker? := target.marker?)
            some ((fixedInputs g b args true,inputs),ids)
          else none
          let spellings := if both && !pairs.isEmpty then
            spellingPaths.push (false,[]) else spellingPaths
          -- One requirement can use a caller spelling and a row
          -- together. Independent defaults can vary separately.
          let picks := if alternatives.isEmpty then [] else
            let names := (pairs.take (pairs.length - choices_[0]!.length)).map (role ·.operand)
            if together.any (fun group => names.any group.contains) then [] else names
          if fixed then
            let key := (rows.map (fun row => row.2 ++ row.1.map (·.text)),before?.map Prod.snd,picks,both && !pairs.isEmpty)
            let (seen,frames) := provided.containsThenInsert key
            provided := frames
            if seen then continue
          for (joined,path) in spellings do
            if !path.isEmpty && !picks.isEmpty then
              let keys := path.map (role ·.1)
              unless joint.get.any (fun group => keys.all group.contains && picks.any group.contains) do continue
            let issued := if !projectedSlots && captures.isEmpty then rows.map fun (batch,values) => (batch,values,[]) else
              rows.flatMap fun (batch,values) =>
                let entries := if projectedSlots then (holes ++ captures).zip values else captures.zip (values.drop holes.length)
                let env := Std.HashMap.ofList entries
                let paths := forward.get.foldr (init := [[]]) fun query paths =>
                  let choices := query env
                  paths.flatMap fun path => choices.map (· ++ path)
                paths.toArray.filterMap fun homes => do
                  if let some (word,_) := target.row? then
                    let place? : Option (String × CellOrigin) := columnMatch? (leadingName word)
                      (fun test => homes.find? (fun k => test k.1))
                    guard (place?.all (·.2.home.1 == target.file))
                  return (batch,values,homes)
            for (batch,values,homes) in issued do
              let (operands,hints) := if columns.isEmpty && members.isEmpty then (batch,[]) else
                (batch.take target.operands.length,batch.drop target.operands.length)
              let spelled := if hints.isEmpty && components.isEmpty then fun _ => none else
                let spelling := rowSpelling f target.operands declared route joined alternatives path
                  (hints.take members.length) (hints.drop members.length) components
                if settled.isEmpty then spelling else
                  fun p => if settled.contains p.key then none else spelling p
              if fixed && homes.isEmpty then
                let args := values.map (fun t => (t,none)) ++ operands.map fun p =>
                  (p.text,if omitted p || p.input.captured then none else spelled p)
                let (seen,frames) := delivered.containsThenInsert (args,before?.map Prod.snd)
                delivered := frames
                if seen then continue
              let mut available_ := if g.assembly then lexical.get else links.get
              let mut tuple? := tuple?
              let mut bound : Captured := {}
              let mut issued : Captured := {}
              let suppliedValue := fun k v =>
                let site? := (homes.find? (·.1 == k)).map Prod.snd
                -- The supplied cell carries its owner's spelling. An
                -- open column still has no fixed value at this site.
                let supplied := !defaults.contains v && (argument? local_ v).isSome && site?.any (·.literal)
                let home := site?.elim f.definitionId (·.home)
                if supplied then issue home {} (.pure {}) v none else issue home local_ bindings v none
              for k in captures, v in values.drop holes.length do
                let value := suppliedValue k v
                if chosenOperands.contains k then
                  issued := issued.insert k value
                  continue
                bound := bound.insert k value
                -- A quoted public input can also supply the unquoted
                -- hole. Installing the quote must keep that input.
                if retain && k.front == '`' && (links.get[k]?).any (·.argument) then
                  let name := role k
                  let hole := marker name
                  if input? inputs.get hole == some k &&
                      !loops.any (fun l => l.names.contains hole || l.names.contains name) then
                    let prior? := (declared[k]?.join).map fun a =>
                      {a with spelling? := some {a.spelling?.getD {} with component := true}}
                    bound := bound.insertIfNew hole prior?
                    available_ := available_.insertIfNew hole links.get[k]!
                if retain then available_ := available_.insert k {text := v}
              -- Transfer the selected field through its declared aliases.
              -- A required list has no sample rows. An open default also
              -- admits an unresolved field beside the concrete values.
              let mut fields_ : Keys := {}
              if projecting && late && (loops.any (·.argument?.isSome) || operands.any (·.text.contains '`')) then
                for p in operands do
                  if omitted p || p.input.captured then continue
                  let key := operandText p
                  let some (l,i) := statementField? loops key | continue
                  let name := l.names[i]!
                  let a := (input? available_ key).getD {text := key}
                  -- An unfilled column shadows even a fixed helper default.
                  let supplied := callerColumn links l
                  let inherited := supplied && (input? links.get key) == some a
                  let a : Link := if inherited then {text := key} else a
                  if a.argument || Frame.Family.roleKey a.text != Frame.Family.roleKey key then continue
                  -- A whole quote can read a plain column. A marked
                  -- binder instead keeps its own interpolation role.
                  let whole := key.front == '`' && name == Source.memberName key
                  if supplied then
                    available_ := available_.insert key {a with kind := .caller}
                    if whole then fields_ := fields_.insert key name
                  else if whole then
                    if let some field := input? available_ name then available_ := available_.insert key field
                    else if l.rows.size == 1 then available_ := available_.insert key {text := l.rows[0]![i]!}
              let keys := if retain then bound.toList else []
              let current := local_.insertMany keys
              let read := read (if !retain then bindings else bindings.map (·.insertMany keys))
              let apply := if !retain then supply else
                let give := issue f.definitionId current (bindings.map (·.insertMany keys))
                fun text values => (give text values).map fun a =>
                  match a.worker? with
                  | some head =>
                    if head.site != f.definitionId then a else
                    let earlier := if head.defaulted then head.earlier else
                      declared.toList.map fun (k,v) => (k,v.map (·.toBinding))
                    let cells := keys.map fun (k,v) => (k,v.map (·.toBinding))
                    {a with worker? := some {head with earlier,cells}}
                  | none => a
              let fieldNames := fields_
              let apply := if fieldNames.isEmpty then apply else fun text values =>
                apply (fieldNames.getD text text) values
              let roles := if bound.isEmpty && issued.isEmpty then (fun _ => none) else
                selectedRole? f.definitionId inputs declared bound target.operands aliases pairs issued
              let args := if !retain then operands else
                selectedOperands local_ bound renamed pairs target.operands operands
              let args := if lexicalNames.isEmpty then args else
                args.map fun p => lexicalNames[p.key]?.elim p fun text => {p with text}
              if retain then
                let r ← get
                if let some scope := tuple?.bind (r.tuples[·]?) then
                  let owner := {scope with
                    early := scope.early.insertMany keys, local_ := scope.local_.insertMany keys,
                    route := .pure available_, links := .pure available_, loops := [], dispatch := []}
                  tuple? := some r.tuples.size
                  modify fun r => {r with tuples := r.tuples.push owner}
              let slots := if !g.statements && !projected then {} else
                (holes.zip values).foldl (init := inherited) fun slots (k,v) =>
                  if v == k && free.contains k then slots else
                  let value := (bound[k]?).getD (if projectedSlots then suppliedValue k v else supply v none)
                  let renamed := (input? inputs.get k).any fun key =>
                    !(links.get[key]?).any (fun a => a.kind == .fixed && a.text == key)
                  let value := if renamed then value.map fun a => {a with suppliedColumn := true} else value
                  slots.insert k value
              -- A marked column can fill a list or supply a name's leading segment.
              let fixed := Thunk.mk fun _ => literals slots
              let apply := if slots.isEmpty then apply else fun text values =>
                (apply text values).map fun a =>
                  if a.text.front == '[' && a.text.contains '{' then
                    {a with text := Frame.Substitution.text a.text fixed.get}
                  else if a.text.front == '{' && composed a.text then
                    (composedName a.site slots a.text).getD a
                  else a
              -- Keep the selected file with the column even when this
              -- operand also has a distinct lexical use.
              let spelled := if !retain && lexicalNames.isEmpty then spelled else fun p =>
                let hint? := spelled p
                if lexicalNames.contains p.key then
                  hint?.map fun h =>
                    let prior? := privateSlots[p.key]?.bind fun k => bound[k]?.join
                    let whole? := h.whole?.map fun (owner,text) =>
                      (prior?.elim owner (·.site),text)
                    {h with whole?,exact := true,lexical := true}
                else if p.text.front != '`' || current.contains p.text then hint? else
                let name := Source.memberName p.text
                if declared.contains name then hint? else
                let key := if aliases[p.text]? == some name then name else marker name
                (argument? bound key).elim hint? fun a =>
                  some {hint?.getD {} with whole? := some (a.site,a.text),exact := true}
              -- Restore the callee's names after capturing the explicit operands.
              let slots := hidden.fold (init := slots) fun slots name privateKey =>
                (slots[privateKey]?).elim slots fun value => (slots.erase privateKey).insert name value
              for carried in readings, i in [:readings.size] do
                let (supplied,links,actuals) := callInputs b f.definitionId g.definitionId available_
                  args apply read (fun p text values =>
                    -- An unfilled syntax hole first acquires a layout
                    -- when the receiving declaration uses it as a type.
                    if g.statements && !p.input.captured && Frame.Family.bracedName text &&
                        (input? local_ text).isNone then [] else
                    let keys := match namesAt[p.key]? with
                      | some (.value layouts _) => layouts
                      | some (.name refs) =>
                        nominalMatches b.providers {site := f.definitionId,text,refs? := some refs}
                      | _ => layoutTypes b f loops (.pure current) text values (caller := true)
                    if p.input.captured then keys else inputLayouts b fields p.key keys)
                  spelled tuple? privateSlots roles target.marker? (sources := carried) (types := namesAt)
                  (offers := !receivers.open_.isEmpty || !receivers.fixed.isEmpty)
                let mut links := links
                if !slots.isEmpty then
                  let (next,owners) := retainParts slots links (← get).tuples
                  links := next
                  modify fun r => {r with tuples := owners}
                -- Later helpers read the same public inputs that supplied
                -- the list, even if a row has since shadowed their names.
                if rebound || !prices.labels.isEmpty then
                  let names := (linkBindings defaults).insertMany prices.labels.toList
                  links := links.map fun _ a => {a with text := substitute a.text names}
                let supplied := if prices.labels.isEmpty then supplied else
                  supplied.map fun _ value => value.map fun a =>
                    {a with text := substitute a.text prices.labels}
                let enclosing := slots.filter fun k _ => (input? names.get k).isNone
                -- Each sequence has the helper's declared arity.
                let actuals := before?.elim actuals fun (_,ids) => actuals ++ ids
                -- The same spelling in sibling columns can reach different
                -- declarations even when the supplied arguments agree.
                let issuer? := callPath?.bind (·.issuer?)
                -- A supplied or catalog list leaves its rows open. The
                -- invocation can still determine fixed tuple inputs.
                let tuplePath? := if !g.statements || callPath?.isSome then none else
                  (b.tuplePath? <|> b.callPath?).bind fun p => p.enter g.definitionId selectors j []
                let marked := selectedInputs (callPath? <|> tuplePath?) actuals
                let roles := if b.hasCatalogs.get then b.columnNames.get else []
                let use := (g.definitionId,actuals,slots.toList,project?,name?,scope_,issuer?,marked,b.pending,roles)
                if first? == some i then
                  let (repeated,next) := relays.containsThenInsert use
                  relays := next
                  if repeated then break
                let r ← get
                let cached? := r.reports[use]?
                let seen := cached?.any (·.1 == b.subject)
                if seen && !branch && plan?.isNone then
                  modify fun r => {r with rowInputs := cached?.elim r.rowInputs fun (_,item) => item.rowInputs ++ r.rowInputs}
                  continue
                let pos := r.expansions.size
                let child? := if seen || !projecting then none else blockSteps? g scope_.ordered
                let previous := r.rowInputs
                let selectors? ← if seen then pure none else do
                  set {r with rowInputs := []}
                  let choices? := if direct then some {} else fieldChoices?
                  follow g ⟨roles,relay?,b.pending,child?,scope_,supplied,links,before?.map Prod.fst,slots,tuplePath?,callPath?,initializerChoices?,choices?⟩ project? _found
                -- All bound default rows share this invocation. Report their
                -- prices once, even if several syntax arguments are offered.
                let mut priced := false
                if let some path := callPath? then
                  if !scope_.inactive && path.multiple && !seen && initializerChoices?.any (!·.get.defaults.isEmpty) then
                    let key := (path.root.definitionId,path.steps,(operands.filter omitted).map (·.key))
                    priced := (← get).prices.contains key
                    unless priced do modify fun r => {r with prices := r.prices.insert key}
                let next ← get
                let path? := if cached?.isSome then none else callPath?.filter fun p => p.selected && p.multiple
                let key? := path?.map (BodySite.ofPath b.subject)
                -- Issuing one list reads all its rows. An open invocation
                -- still projects its own inserted operands.
                let open_ := path?.any (!·.closed)
                let shared := key?.elim bodies fun k => next.statements.getD k {}
                let shared := if open_ then {shared with operands := bodies.operands} else shared
                let (item,after) := match cached? with
                  | some (_,item) => (item,shared)
                  | none =>
                    -- A dormant call still has to bind the helper's inputs.
                    -- Its selected values and reads never reach the caller.
                    if scope_.inactive then
                      let inputs := target.operands.toArray.map fun (p : Operand) =>
                        Json.mkObj (templateInput p.input id)
                      ({row := Json.mkObj [("inputs", .arr inputs)] : Report},shared) else
                    let displayed := if rebound || !prices.labels.isEmpty then target.operands else operands
                    let (item,after) := expansion g {b with initializerChoices?,callPath := .pure callPath?,priced} displayed supplied links project? selectors? child? enclosing next fieldChoices?.isSome initializerOnly
                      (j != 0 && (!selectors.get.words.isEmpty || !loops.isEmpty && written.contains '`')) shared
                    let (row,roles) := reportRoles item.row [] b.display next.workerRoles[g.definitionId]?
                    let callee := ExpansionTarget.call g.definitionId (selectors?.elim #[] Scopes.targets)
                    ({item with row,callee? := some callee,layouts := plainLayouts roles ++ item.layouts},after)
                -- The emitted row owns this call's settings.
                set {next with rowInputs := item.rowInputs ++ previous, workerRoles := next.workerRoles.erase g.definitionId}
                if after.rows.size > shared.rows.size || after.operands != shared.operands then
                  if let some k := key? then
                    modify fun r => {r with statements := r.statements.insert k after}
                  if project?.isNone && (key?.isNone || open_) then bodies := after
                let row := name?.elim item.row fun n => item.row.setObjVal! "name" (.str n)
                -- Each branch has its own input requirements and instructions.
                let required? := if branch then item.required? else none
                let names? := required?.map fun refs => target.operands.filterMap fun p =>
                  if !omitted p && refs.contains (Frame.Family.unbraced p.key) then some (operandText p) else none
                calls ← record item.callee? row names? pos calls
                if seen then continue
                modify fun r => {r with
                  reports := r.reports.insert use (b.subject,item)
                  cells := item.cells ++ r.cells
                  layouts := item.layouts.reverseAux r.layouts}
        return calls
      let projected := (outer?.isSome || fields?.isSome || site.any (·.selected?.isSome)) && !loops.isEmpty && owner?.isNone
      let choices := targets.toArray.flatMap fun t =>
        if !projected then #[(t,none,[])] else
        let whole := f.statements && outer?.isNone && site.any (·.selected?.isSome)
        let groups := projectedGroups b templates available.get t whole
        let hidden := if whole then {} else inheritedColumns b templates available.get t site local_ groups
        let possible := if groups.size == 1 then [] else
          let names := groups.flatMap id
          let aliases := (site.bind (·.selected?)).elim [] fun matches_ =>
            (matches_ names #[]).toList.map Prod.fst
          -- A fixed column still belongs to its own group when a helper
          -- carries independent defaults through a parameterless call.
          let fixed := (names.toList.map marker).filter fun k => loops.any (·.names.contains k)
          (aliases ++ fixed ++ hidden.keys).eraseDups
        groups.flatMap fun keys =>
          let pending := possible.filter fun key => !keys.contains (Frame.Family.unbraced key)
          let rows : Array ColumnDemand := if let some scope := site.filter (fun _ => whole)
            then wholeCalls scope t keys else #[{holes := keys,hidden}]
          rows.map fun plan => (t,some plan,pending)
      for (target,plan?,pending) in choices do
        if h : target.family.definitionId ∈ available.get then guards := (← review target h plan? pending) ++ guards
      continue
    let keyword := if !top then 0 else if ts[0]?.any (·.text == "asm") then 1 else Frame.Logical.nameIndex ts - 1
    let openHead := top && !ts[keyword]?.any (fun t => Frame.Substitution.procedureHead t.text)
    if selectedKind then
      let selected? := fun i => selectedPattern? f.body j i original choose bound ctx env.defaults
      let heading? := if (choose 0 #["pub"]).isSome then
        let policy := (choose 1 #["policy"]).bind fun _ => selected? 2
        policy <|> selected? 1 <|> selected? 0
        else selected? keyword
      if let some heading := heading? then
        typedPatterns := typedPatterns.insert j heading
        unread := (unread.insert j).insertMany (if heading.inherits then region.settings else [])
      else if dataHead raw then
        typedPatterns := typedPatterns.insert j {resolved := header.text.get,written := header.text.get}
    let workers := if top || !(typed || groups || opens || settings) then #[] else
      Frame.WorkerSites.headings workerKeys.get original.get (nestedAfter last) fun key op => (select key #[op]).isSome
    -- An emitted heading may have a public or a public policy prefix.
    for n in [:(if top then min 3 ts.size else workers.size)] do
      let closure := !top
      let (op,i,words) := if closure then workers[n]! else (0,n,ts)
      let head := words[i]!
      let live := closure && !inherited.inactive && (!f.statements || sites.get.active j)
      if live then
        let word := selectorName head
        if let some arg := argument? local_ word then
          let offer? := if arg.worker?.isNone then none else
            let loops := headerLoops j
            let o : OperandScope := {
              family := f, line := j, early := local_, route := links, local_, links,
              inputs, loops, dispatch := loops, procedural := true, sites }
            some (⟨o,none,word⟩ : WorkerOffer)
          reviewWorkerValue templates b scope arg offer?
      let modifier := openHead && i != keyword &&
        ((i == 1 && (choose 0 #["pub","asm"]).isSome) ||
          (i == 2 && (choose 0 #["pub"]).isSome && (choose 1 #["policy"]).isSome)) &&
        original.get[i+1]?.any (fun t => headingName t.text)
      let literal := if closure then head.text == "fn" else Frame.Substitution.procedureHead head.text
      unless closure || literal || modifier || i == keyword do continue
      let symbolic := modifier || !literal
      let heading := if !closure && symbolic then original.get else words
      let tail := heading.extract (i+1) heading.size
      let some head := if literal then some head else
          (choose i (if closure then #["fn"] else headerForms)).map fun form => {head with text := form}
        | continue
      if closure then
        if op > 1 && live then
          let operand := selectorName words[op-1]!
          let ty? := if (argument? local_ operand).any (·.text.front == ':') then some operand else
            let place := if words[1]!.text != ":" && (choose 0 #["using"]).isSome then
              Frame.Logical.Layout.Line.usingName words 0 else 0
            if place+2 < op && (choose (place+1) #[":"]).isSome then
              some (Frame.DeclarationFamily.tokenText {path := f.file,tokens := words,pos := place+2} op)
            else none
          if let some ty := ty? then
            stored j ty
            if ty.contains '{' && b.callPath?.any (!·.closed) then
              -- In this column scope the same annotation has the same suppliers.
              let key := (headerRows.get.sites[j]?.getD 0,ty)
              unless workerHeads.contains key do
                workerHeads := workerHeads.insert key
                if workerLines.back? != some j then workerLines := workerLines.push j
        if projecting && !Frame.Logical.hasBodyMarker tail then
          -- The arguments of `if try proc` can look like a worker binding.
          -- When the caller supplies the callee or interface, keep both uses.
          let binding := words[op]!.text == ":="
          let test := !binding && (choose 0 #["if"]).isSome && (choose 1 #["try"]).isSome
          let key := selectorName words[2]!
          let fixed := test && (input? inputs.get key).isNone && (site?.bind (·.column? key)).isNone
          unless !binding && control || fixed && (b.names f.file).procedures.contains key do
            let outer := if test && !(fixed && (b.names f.file).protocols.contains key) then scope_
              else {ordered := inherited.ordered : ReturnScope}
            let target := {outer with worker? := some (headingText tail,f.definitionId,j)}
            nests := (Frame.FamilyBody.padding f.body[j]!,target) :: nests
        -- A bare worker has only its supplied heading or stored method.
        if tail[0]?.any (fun t => t.text matches "=>" | "<eof>") then continue
      let pre := if closure then #[head,head.toSite.token "_"] else #[head]
      let policy := i == 2 && ts[0]!.text == "pub" && ts[1]!.text == "policy"
      let public_ := policy || (i == 1 && ts[0]!.text == "pub")
      let assembly := i == 1 && head.text == "fn" && Source.Headers.assemblyPrefix ts
      let signature := head.text == "signature"
      let emitted := top && !closure && (i == 0 || public_ || assembly || modifier)
      let lexicalHeading := ts
      let ts := if emitted && !symbolic && !assembly && !signature then (Source.Headers.coreBody? ts).elim ts (·.header ts)
        else pre ++ tail
      let found? := if groups then
        readSignatures f scope local_ (Thunk.mk fun _ => headerLoops j) written i original pre ts else none
      let defaults := if found?.isSome && (interpolated || !(headerLoops j).isEmpty)
        then {env.defaults with issuer? := some (issuer found?)} else env.defaults
      let mut shape := none
      let mut inputs := false
      if !symbolic && emitted && signature then
        let current : Frame.HeaderScope := ⟨env.signatures,env.defaults⟩
        if Frame.Logical.isDefaults ts then
          if markedSetting header then marked := marked.insert j
          if let .ok next := Frame.Logical.signatureScope current f.file ts then
            regions := regions.set! k (region.setDefaults j variableSlot next.defaults)
          else unread := unread.insert j
          continue
        let mut next := current
        if let .ok (tokens,h) := Frame.Logical.readNamed {current with defaults} f.file ts then
          let sig := tokens.extract 2 (tokens.size-1)
          inputs := Frame.Logical.InputGroup.eligible sig
          shape := some h
          next := (Frame.Logical.HeaderScope.define current tokens[1]!.operandName.unquoted sig h).toOption.getD current
        callerRows := {}
        regions := regions.set! k {region with
          inputs := {values := local_.insert tail[0]!.text none},
          env := {env with signatures := next.signatures,defaults := next.defaults}}
      else if (typed || emitted || settings) && !(emitted && symbolic) then
        let header := Frame.Logical.parseTokens f.file none ts env.signatures defaults
        shape := (if assembly then header.bind (Source.Headers.assemblyHeader ts) else header).toOption
      if settings && live then
        workerListSettings f b known ts sites j
        workerSettings f b known ts (literal || words[op]!.text == ":=") shape sites j
      let mut applied := false
      let mut settings? := some []
      if let some h := shape then
        if !region.sites.isEmpty || region.fallback?.any retain then
          let lexical := inLoop || !marked.isEmpty
          settings? := region.usedSettings variableSlot h (if lexical then some retain else none)
          applied := lexical && settings?.all (!·.isEmpty)
        if emitted then
          let form := if assembly then "asm fn" else if policy then "policy " ++ head.text else head.text
          let mode := if env.arithmetic == f.arithmetic then none else some env.arithmetic.text
          modify fun r => {r with headers := r.headers.push ⟨j,form,public_,inputs,mode,h,header⟩}
      else if emitted then
        unread := (unread.insert j).insertMany region.modes
        unless region.fallback?.all unread.contains && region.pending.all unread.contains do
          let sample := if symbolic && interpolated then pre ++ lexicalHeading.extract (i+1) lexicalHeading.size else ts
          settings? := region.headingSettings f.file defaults typedPatterns[j]? variableSlot symbolic sample
      if let some settings := settings? then unread := unread.insertMany settings
      else
        unread := unread.insertMany (region.fallback?.toList ++ region.pending)
        regions := regions.modify k fun r => {r with pending := []}
      -- A physical header can borrow storage without naming any slot types.
      if (typed || (needed && emitted && written.contains '%')) && (closure || shape.isSome) then
        let p? := shape.bind fun h => h.declaration.procedure
        let annotations := p?.elim [] fun p => frameTypes p.frame true
        let scope := if f.statements && j > 0 then headerRows.get.at? j else group
        let header := if closure then {header with text := Thunk.mk fun _ => headingText ts} else header
        let reviewed? := if !applied then none else
          some fun (p : Frame.Logical.Parameter) => (p.typeRole?.bind region.setting?).any retain
        let args := Thunk.mk fun _ =>
          if typed then
            let logical := if p?.any (·.frame.logical.isSome) then shape else none
            headingTypes f b identity typeInputs.get scope (issued j) header (p?.elim "" (·.name)) annotations logical reviewed?
          else headingFrames f b local_ (scope.elim [] (·.loops)) (issued j) header annotations
        modify fun r => {r with types := args :: r.types}
      if let some found := found? then
        modify fun r => {r with signatures := r.signatures ++ found}
  unless unread.isEmpty do
    let written := fun site => (typedPatterns[site]?.map fun p => (site,p.written)) <|> pattern f.body site
    modify fun r => {r with typedPatterns,patterns := unread.toArray.filterMap written}
  if needed && !f.statements then
    for (site,text) in (← get).patterns do
      let text := typedPatterns[site]?.elim text (·.resolved)
      let group := selected.at? site
      let env := group.elim (if text.contains '{' then identity.get else {}) (·.bindings)
      let (name,types) := patternTypes text env
      let args := headingTypes f b identity local_ group (issued site) ⟨text,.pure text⟩ name types
      modify fun r => {r with types := .pure args :: r.types}

  unless workerLines.isEmpty do
    let callers := columnGroups selectors headerRows workerLines fun _ block columns =>
      (callerWorkers? b templates block columns).map (block[0]!,·)
    let mut seen : Std.HashSet (List (String × String)) := {}
    for j in workerLines do
      let some (first,args) := callers.get j | continue
      unless first == j do continue
      for arg in args.reverse do
        if seen.contains arg.refs then continue
        seen := seen.insert arg.refs
        -- A leading caller hole can leave just its siblings in scope.
        let supplied := fun (ref : String × String) => ref.2.front != '{'
        let refs := arg.refs.filter supplied
        unless refs.isEmpty do
          recordWorker b (arg.refs.head?.filter supplied) {arg with refs? := some refs}

  unless layoutLines.isEmpty do
    let choices := (passed?.bind (·.fieldChoices?)).elim (Core.deferredIndex fun _ =>
      (b.callPath?.bind fun path => issuedFields? b.issuedBooks path layoutLines).getD {}) Thunk.pure
    let ambient := Core.deferredIndex fun _ =>
      (b.callPath?.bind fun path => callerFields? b.issuedBooks path b.subject templates layoutLines).getD {}
    let grouped := columnGroups selectors headerRows layoutLines fun _ block columns =>
      b.callPath?.bind fun path => callerFields? b.issuedBooks path b.subject templates block columns
    let project := fun j (loops : List Frame.Family) =>
      if loops.isEmpty then ambient.get else (grouped.get j).getD {}
    let known := layoutInputs known links
    let selection := selectorSlots f known copies headerRows
    let workers := layoutScopes f b known outer? (← get).headers
    let nested := layoutCalls b selectors headerRows layoutLines
    for j in layoutLines do
      let layouts := suppliedLayouts f {b with layout := workers[j]!} known links choices sites selection j (project j) nested
      unless layouts.isEmpty do modify fun r => {r with layouts := layouts.reverseAux r.layouts}
  let selected := if guards.isEmpty then selected else selectors.get
  let scopes := selected.guarded guards (passed?.isNone && !(← get).expansions.isEmpty) plan?
  if !f.statements || (scopes.active && passed?.isNone) then modify fun r => {r with scopes}
  return if scopes.active then some scopes else none

/-- Remove the selected fragment from this path and share identical
    calls across sibling paths. -/
private def headerReads (f : Frame.DeclarationFamily) (b : Review)
    (roles : Frame.PlaceTypes) (needed : Bool) (templates : Thunk Source.FamilyMap)
    (available : Thunk (Std.HashSet Origin)) (passed? : Option Passed) (outer? : Option Projection) : HeaderScan (Option Scopes) :=
  scanHeaders f b roles needed templates available passed? outer? fun g supplied project? _found =>
    -- Once every nominal in this file was reached, only crossing into
    -- another scope can introduce types a local helper still needs.
    let own := if (reviewedSettings g).isEmpty then roles else
      ((b.roles.get[g.definitionId]?).bind (·.get.toOption)).getD roles
    ReviewScan.call fun _ =>
      headerReads g {b with tuplePath? := supplied.tuplePath?, callPath := .pure supplied.callPath?, initializerChoices? := supplied.initializerChoices?} own (needed || g.file != f.file) templates
        (.pure (available.get.erase g.definitionId)) (some supplied) project?
termination_by available.get.size
decreasing_by exact fewerFamilies _found

/-- The two sources of nominal bindings in `Files.headerScopes`. -/
private def declaredTypes (files : Source.Files) : Thunk Bool :=
  Core.deferredIndex fun _ =>
    !files.templateBindings.isEmpty || files.names.values.any (fun n => !n.nominals.isEmpty)

private structure TemplateFact where
  row : Json
  offers : List (String × String)
  deriving Inhabited

private structure FileTemplates where
  file : String
  scope : Thunk Source.FamilyMap
  entries : List (String × String)

/-- Both file and package views use the defining header reader. The package
    contract keeps canonical identities. File queries display lexical names. -/
private def templateRows (files : Source.Files) (paths : List FileTemplates) (available : Thunk (Std.HashSet Origin))
    (display? : Option Frame.TypeNames) (qualified : Frame.TypeBindings)
    (close : Json → List String → Json) : Except String (Std.HashMap String TemplateFact × List String) := do
  let display : Thunk Frame.TypeNames := .pure (display?.getD {})
  let spell := display?.elim id (·.resolve)
  let hasTypes := declaredTypes files
  let hasCatalogs := Core.deferredIndex fun _ => files.names.values.any fun n => !n.codes.isEmpty || !n.tables.isEmpty
  let mut facts : Std.HashMap String TemplateFact := {}
  let mut allTypes := []
  for ⟨file,templates,wanted⟩ in paths do
    if wanted.isEmpty then continue
    let names := files.names[file]!
    let owner? := files.preambles[file]?.bind (·.owner?) <|> (_root_.System.FilePath.mk file).fileStem
    let labels : SignatureNames := {owner?,visible := names.nominals,qualified := .pure qualified}
    let defs := files.families.getD file {}
    let scope := files.frameImports.getD file {}
    let groups := scope.ownInputs
    -- Sibling aliases share the original layouts plus this file's peer grants.
    let headers : Thunk Source.Headers.Products := Thunk.mk fun _ =>
      let root := (files.readerInputs?.map (·.layouts)).getD {}
      let shapes := {scope.shapes with direct := root.direct.insertMany scope.shapes.direct}
      {shapes,calls := scope.calls}
    let owned := Core.deferredIndex fun _ => Std.HashSet.ofList names.own.nominals.values
    let mut pending := Std.HashSet.ofList names.nominals.values
    let mut reports := {}
    let mut tuples := #[]
    let mut clauses := {}
    let mut schemas : Std.HashMap (String × String) TemplateSchema := {}
    for (name,symbol) in wanted do
      let some f := defs[name]? <|> groups[name]? | continue
      let schema ← templateSchema f display (defining := names.nominals) (labels := labels)
      let mut types := schema.types
      let mut row := schema.data.setObjVal! "arithmetic" (toJson f.arithmetic.text)
      if display?.isNone then row := row.setObjVal! "name" (toJson symbol)
      if f.assembly || display?.isNone then row := row.setObjVal! "assembly" (toJson f.assembly)
      let bindings : Review :=
        {parameters := f.parameters,plan? := schema.plan?,subject := name,display := spell,hasTypes,hasCatalogs,toHeaderBindings := (files.readerInputs?.map (·.bindings file)).get!,
         shapes := scope.shapes,headers,tables := fun owner => (files.frameImports.getD owner {}).calls.tables,
         names := fun owner => ((files.names[owner]?.map (·.toFileExports)) <|>
           files.templateBindings[owner]?).getD {}}
      let callPath := Thunk.mk fun _ => f.statement?.map fun _ => CallPath.start f name templates
      let bindings := {bindings with callPath}
      let roles ← bindings.enter (.family f.arithmetic f.definitionId (reviewedSettings f)) {}
      let known := Thunk.mk fun _ => fixedInputs f bindings {}
      let visit := fun (project? : Option Projection) =>
        let initial := project?.elim {} fun _ =>
          memberBody f bindings known.get project?
        let scan := headerReads f bindings roles (f.file != file || !pending.isEmpty)
          templates available none project?
        ReviewScan.finish scan {initial with reports,clauses,tuples}
      let content := fragmentContent f
      let projection : Projection := {origin := f.definitionId,fields := [],inputs := []}
      let memberCalls := content == .members && hasTypes.get &&
        f.body.any (fun s => Frame.FamilyDirective.invokes s.toSubstring)
      let mut project? := if content == .members && !memberCalls then some projection else none
      let mut reads := visit project?
      -- A known member helper or a caller-selected target can supply
      -- rows. Retain the intervening selectors and fixed arguments.
      -- A nested call can select imports invisible in this file.
      -- Keep their order even if two calls have identical public rows.
      let mut imports := reads.layouts.filterMap fun ref =>
        if owned.get.contains ref.key then none else some (spell ref.key)
      let mut selectors := selectedImports reads.layouts.reverse spell
      if memberCalls || (content == .delegation && reads.delegated) then
        project? := some projection
        let members := visit project?
        -- A syntax-only delegation can run as a statement too. Preserve
        -- that visit's ordered selections if member projection binds
        -- different nominal types, even within the same inventory.
        unless reads.layouts == members.layouts do
          imports := reads.layouts.map (spell ∘ TypeSelection.key)
          types := reads.layouts.map (·.key) ++ types
        reads := members
      reports := reads.reports
      tuples := reads.tuples
      clauses := reads.clauses
      types := reads.layouts.map (·.key) ++ types
      for ref in reads.types.reverse.flatMap (·.get) do
        let ty := ref.key
        types := ty :: types
        let grouped := Source.hasMarker ty '%'
        let key := if !grouped then ty else
          let n := ty.drop 1
          if pending.contains n then n else (Identifier.qualified n).elim n Prod.fst
        -- Two imports can exchange names without changing the set of types
        -- or layouts. Keep each family's selections, including repeated uses.
        unless pending.contains key && grouped == scope.calls.frames.contains key do continue
        if owned.get.contains key then
          pending := pending.erase key
          continue
        let target := if grouped then Source.frameMarker display.get.bindings ty else spell ty
        if let some n := ref.selector? then
          selectors := selectors.push (.arr #[.str n,.str target])
        else imports := target :: imports
      let mut signatures := #[]
      for use in reads.signatures do
        let key := (use.file,use.name)
        let contract ← if let some c := schemas[key]? then pure c else do
          let c ← templateSchema use.family display (labels := labels)
          schemas := schemas.insert key c
          pure c
        types := contract.types ++ types
        let data := if use.varies then contract.data.setObjVal! "name" (toJson use.name) else contract.data
        signatures := signatures.push data
      unless signatures.isEmpty do row := row.setObjVal! "signatures" (.arr signatures)
      for (method,uses) in [(true,reads.methods),(false,reads.workers)] do
        let mut entries := #[]
        for (owner,key) in uses.toList.eraseDups do
          let calls := (files.frameImports.getD owner {}).calls
          let scope := calls.definitions[owner]?
          let callee? := if method then calls.firstTarget? key scope else do
            let target ← (scope.getD (bindings.names owner)).procedures[key]?
            return (key, ← calls.find? (Source.Targets.bound target))
          let some (name,call) := callee? | continue
          let shape := frameSignatureInfo calls name call display.get labels
          let title := if method then [("interface",toJson key),("name",toJson call.frame.member.get!.name)]
            else [("name",toJson key),("kind",toJson shape.kind)]
          entries := entries.push <| Json.mkObj (title ++ shape.roles)
          types := (typeRoots (frameTypes call.frame true)).filter (!call.typeParams.contains ·) ++ types
        unless entries.isEmpty do row := row.setObjVal! (if method then "methods" else "offeredWorkers") (.arr entries)
      let (generated,captured) := reads.toGenerated.report row f (display?.getD {}) labels
      types := captured ++ types
      row := addExpansions generated reads.expansions
      let (catalog,_) := templateConstants f bindings known (decls? := some reads) (outer? := project?)
      row := catalog.report row spell (constants catalog.cells ++ reads.cells) imports.reverse selectors
      types := catalog.layouts.map (·.key) ++ types
      let settings? := if f.statements then reads.workerRoles[f.definitionId]? else
        if f.roles.isEmpty then none else some roles
      (row,types) := reportRoles row types spell settings?
      let offers := reads.offers.reverse.filterMap fun use => do
        let target ← (bindings.names use.file).templates[use.name]?
        return (use.name,target)
      facts := facts.insert symbol ⟨close row types,offers⟩
      allTypes := types ++ allTypes
  return (facts,allTypes)

/-- A caller can receive a lexical fragment and pass it another helper.
    Number the reachable contracts once per declaration so shared
    dependencies and cycles use the same entries. -/
def templateFacts (files : Source.Files) (selected : Source.Symbols)
    (display? : Option Frame.TypeNames := none) (qualified : Frame.TypeBindings := {})
    (close : Json → List String → Json := fun row _ => row) : Except String (Json × List String) := do
  if selected.isEmpty then return (Json.mkObj [],[])
  let scopes := Thunk.mk fun _ => (files.templateScopes files.families).get
  let available := Thunk.mk fun _ => Std.HashSet.ofList <| files.families.values.flatMap fun m =>
    m.values.map (·.definitionId)
  let read := fun paths => templateRows files paths available display? qualified close
  let paths : List FileTemplates := files.names.toList.map fun (file,names) =>
    ⟨file,Thunk.mk fun _ => (scopes.get file).definitions,names.own.templates.toList⟩
  let wanted := Std.HashSet.ofList selected.values
  let (facts,roots) ← read (paths.map fun path => {path with entries := path.entries.filter (wanted.contains ·.2)})
  let hidden := Core.deferredIndex fun _ => Std.HashMap.ofList <| paths.flatMap fun path =>
    path.entries.map fun item => (item.2,Thunk.mk fun _ => read [{path with entries := [item]}])
  let inspect := fun (key : String × String) => do
    if let some fact := facts[key.2]? then return (key,fact,[])
    let some target := hidden.get[key.2]? | throw s!"unknown fragment '{key.1}'"
    let (private_,types) ← target.get
    return (key,private_[key.2]!,types)
  let mut rows := []
  let mut types := roots
  for (name,id) in selected do
    let some fact := facts[id]? | continue
    let mut row := fact.row
    unless fact.offers.isEmpty do
      let found ← Analysis.Reachable.foldFromRoots fact.offers inspect
        (fun entry => do return (← entry).2.1.offers)
        (fun items entry => entry.toOption.toList ++ items) []
      let offers := found.value.reverse
      let slots := Std.HashMap.ofList (offers.map Prod.fst).zipIdx
      let linked := fun (f : TemplateFact) => if f.offers.isEmpty then f.row else
        f.row.setObjVal! "fragmentOperands" (toJson (f.offers.map (slots[·]!)))
      let contracts := offers.map fun ((label,_),item,_) => (linked item).setObjVal! "name" (.str label)
      row := (linked fact).setObjVal! "offeredFragments" (.arr contracts.toArray)
      types := offers.flatMap (·.2.2) ++ types
    rows := (name,row) :: rows
  return (Json.mkObj rows,typeRoots (Analysis.unique types))

end Vive.Surface.Driver
