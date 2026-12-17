-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Closure.Environment
import Vive.Surface.Frame.Declaration
import Vive.Surface.Frame.Family.Arguments
import Vive.Surface.Frame.LocalSyntax
import Vive.Surface.Frame.PlaceBinding
import Vive.Source.Signature.Labels

/-! Resolve the header and enclosing places of a lexical closure before
    the lowerer or the source reader visits its body. -/
namespace Vive.Surface.Frame.Closure

/-- The disjoint subtrees along a selected member's path. Within each
    subtree a direct projection and all its aliases share one capture. -/
private def siblings (shapes : RecordShapes) (root ty : String) : List String → List String
  | [] => []
  | selected :: path =>
    ((shapes.fields ty).toOption.getD []).flatMap fun (field,t) =>
      let child := root ++ "." ++ field
      if field == selected then siblings shapes child t path else [child]

/-- When one member holds the selected collection, capture disjoint
    siblings by their own physical place. Paths in the same sibling
    share a single capture. -/
private def sibling (root : String) : List String → List String → Option (String × List String)
  | a :: path, b :: storage =>
    let child := root ++ "." ++ a
    if a == b then sibling child path storage else some (child,path)
  | _,_ => none

/-- An opened record parks its fields in individual locals. A stored
    function inside a shared worker captures the outer environment's
    field, so its snapshot contains the value and cannot retain a loan. -/
def captureOwner (path : NamedPlace) (resolve : String → String) (storage : List String) (stored : Bool) : NamedPlace :=
  let key := ".".intercalate (("#" ++ path.root) :: path.fields.map Token.text)
  match (resolve key).splitOn "." with
  | root :: fields =>
    let member? := if storage.head? == some root then sibling root fields (storage.drop 1)
      else if stored && root == Environment.receiverSlot then fields.head?.map fun n => (root ++ "." ++ n,fields.drop 1)
      else none
    let (root,fields) := member?.getD (root,fields)
    {path with root,fields := locatedFields fields path.fields}
  | [] => path

def stored (c : Cursor) :=
  (Logical.typedInitializer? c.tokens c.pos).any (fun eq => Logical.Layout.Line.functionBody c.tokens (eq+1))

/-- Use the typed declaration's located operator when the author supplied one. -/
def starts (c : Cursor) (form : LocalHead) : Bool := Id.run do
  let ts := c.tokens
  let next := c.pos+1
  if let .typed eq := form then return Logical.Layout.Line.functionBody ts (eq+1)
  return Logical.Layout.Line.word ts next ":=" && Logical.Layout.Line.functionBody ts (next+1)

structure Selection where
  source : Token
  index : Expr
  fallback? : Option Token

def Selection.failure? (sel : Selection) := sel.fallback?.map Token.text

def Selection.store (sel : Selection) := sel.source.text

/-- A region selection names the type at the address instead of a collection. -/
def Selection.regionType? (sel : Selection) : Option String :=
  if sel.store.startsWith "region<" && sel.store.endsWith ">" then
    some ((sel.store.drop 7).dropRight 1)
  else none

structure Binding where
  key : Token
  spec : Option Token
  moveAll : Bool
  fn : Token
  params : Array Token
  selection? : Option Selection := none

private def parameters (stops : List String) : Parse (Array Token) :=
  Parser.manyWhile (fun t => !([";","<indent>","<eof>"] ++ stops).contains t.text) Surface.take

def binding : Parse Binding := do
  let site ← Surface.peek
  let compact := [":",":="].contains (← Surface.peekAt 1).text
  if site.text == "edit" && !compact then
    discard Surface.take
    let source := (← Surface.peek).placeKey
    let store ← collectWord ["["] fun parts t => symbolText (if parts.isEmpty then source else t)
    Surface.expect "["
    let index ← valueExpression
    Surface.expect "]"
    Surface.expect "as"
    let inputs := (← parameters ["->","?","else"]).filter (·.text != ",")
    let key ← match inputs.toList with
      | first :: second :: _ => pure (if first.text == ".." then second else first)
      | [first] => pure first
      | [] => Surface.syntaxError site "expected the name of the selected resident"
    let outputs ← parameters ["?","else"]
    let failure? ← if ← Surface.accept "else" then pure (some (← parseName))
      else Surface.expect "?" *> pure none
    let t := site.toSite.token
    let params := inputs ++ #[t ")"] ++ Logical.Direct.finish (outputs.push (t "<eof>")) 0
    return ⟨key, none, false, t "fn", params, some ⟨{source with text:=store},index,failure?⟩⟩
  let t ← parseName
  let atType ← Surface.peekAt 1
  let spec := (← localAnnotation).map atType.toSite.token
  Surface.expect ":="
  let moveAll ← Surface.accept "move"
  let fn ← Surface.peek
  Surface.expect "fn"
  return ⟨t, spec, moveAll, fn, ← parameters [], none⟩

/-- References inside the worker still have the private spelling.
    Only a formal can shadow the enclosing place. -/
private def shadows (h : Logical.Header) (binders : List Token) : List (String × NamedPlace) :=
  let roles := binders.filterMap fun t => do
    let key := t.placeKey
    let role ← key.privateSpelling? key.text
    return (key.text,Source.memberName role)
  if roles.isEmpty then [] else
  let formals : Std.HashMap String Source.Formal :=
    h.declaration.procedure.get!.frame.formals.foldr (fun f slots => slots.insert f.name f) {}
  let fields := h.inputs.foldr (init := Std.HashMap.emptyWithCapacity) fun p m =>
    match p.inputPath with
    | [] => m
    | root :: _ => m.insert root (p :: m.getD root [])
  roles.flatMap fun (key,role) =>
    if let some f := formals[role]? then
      [(key,⟨f.type.getD "word",SourceSlots.operandName role,[],[]⟩)]
    else (fields.getD role []).map fun p =>
      (".".intercalate (key :: p.inputPath.tail),⟨p.ty,SourceSlots.operandName p.name,[],[]⟩)

/-- The editor yields a named role into the enclosing lexical place. -/
def editorPlace (aliases : List (String × NamedPlace)) (f : Source.Formal) : String :=
  ((aliases.find? (·.2.root == f.name)).map (·.1)).getD f.name

/-- Lenders use the worker's own formal names. Resolve the remaining
    qualified lenders against the places still visible for capture. -/
def capturedLoans (h : Logical.Header) (fields : List (String × NamedPlace)) : Logical.Header := Id.run do
  let groups := h.inputGroups
  if groups.widths.isEmpty && fields.isEmpty then return h
  let needs := fun (t : String) => t.contains '@' && (!fields.isEmpty || t.contains '.')
  let source := fun n =>
    let name := groups.members.getD n n
    ((fields.lookup name).map (·.root)).getD name
  let bind := fun t => if needs t then mapAnchors t source else t
  let frame := TypeNames.mapFrame h.declaration.procedure.get!.frame bind bind
  return {h with declaration := h.declaration.withFrame frame}

/-- An indexed worker always has one live editable input. Resolve its
    selection like a parameter opening and attach it like a capture.
    Authored and fragment-local names share the same exit checks. -/
private def residentHeader (site : Token) (file : Option String) (defaults : PlaceTypes)
    (worker : String) : Parse Logical.Header := do
  let root ← parseName
  let opening? ← if Logical.startsSelector (← Surface.peek) then
    some <$> Logical.selection (root.toSite.token root.text) none else pure none
  let p ← Logical.parameter .inputs defaults "edit" (← Logical.annotation [")"]) root.text
  let p := {p with opening? := opening? <|> p.opening?}
  unless ← Surface.accept ")" do Surface.syntaxError (← Surface.peek) "expected one resident binding"
  let schema := (← Logical.readExits defaults [p]).schema defaults
  schema.header file site ["private"] worker false

private def workerStem := Identifier.privatePrefix ++ "worker"

private def workerKey (site : Site) (name : String) :=
  workerStem ++ toString site.line ++ "_" ++ name

/-- Recover the written name of an opened field in a lifted worker. -/
def workerLabel (slot : String) :=
  if slot.startsWith workerStem then
    ((slot.drop workerStem.length).dropWhile Char.isDigit).drop 1
  else slot

private def Binding.contractRoles (b : Binding) (calls : Callables) (scope : HeaderScope)
    (written : Logical.WorkerNames) : List Token := Id.run do
  let mut inherited := []
  for i in written.annotations do
    if i == 0 || !(b.params[i-1]!.text == ".." || (i == 1 && b.params[0]!.text == ":")) then continue
    let (name,_) := Logical.signatureAt b.params i
    if written.lenders.isEmpty && (calls.fragment? name.toSite).isSome then continue
    let some sig := Logical.signatureFor? scope.signatures scope.defaults name | continue
    let mut names := sig.names
    let slots := Logical.InputGroup.slots sig.tokens
    if slots[1]?.any (·.text == "<captured>") then
      if let some (.ok ps) := scope.defaults.groups.at? slots[2]! then
        names := ps.val.map (fun p => p.inputPath.headD p.name) ++ names
    inherited := names.map name.toSite.token ++ inherited
  return inherited

/-- A literal formal belongs to the worker. A parameter supplied by
    the caller keeps its lexical identity, as do written call labels. -/
private def scopedHeader (b : Binding) (calls : Callables) (h : Logical.Header) (written : Thunk Logical.WorkerNames)
    (inherited : Thunk (List Token)) (held : List (String × String)) :
    Logical.Header × List (String × NamedPlace) := Id.run do
  if calls.bodySites.isEmpty then return (h,[])
  let owned := !(calls.workerOwners b.fn.toSite).isEmpty
  if !owned then
    let first := b.params.find? fun t => t.text == "=>" || privateName t.placeKey.text
    unless first.any (·.text != "=>") do return (h,[])
  let binders := written.get.roles
  let aliases := shadows h (if owned then binders.filter (fun t =>
    (calls.workerAlias? t).isNone && !t.placeKey.text.startsWith workerStem) else binders)
  unless owned do return (h,aliases)
  let binders := if b.selection?.isSome then b.key :: binders else binders
  let groups := h.inputGroups
  let root := fun n => (groups.paths[n]?.bind List.head?).getD n
  let given := Std.HashSet.ofList <| (inherited.get ++ binders).filterMap fun t =>
    if (calls.fragment? t.toSite).isNone then some (root t.operandName.unquoted.text) else none
  let frame := h.frame
  let roots := groups.widths.toList.map Prod.fst
  let names := (roots ++ frame.formals.map (·.name)).filterMap fun n =>
    let root := root n
    if root.front == '#' || given.contains root then none else some (n,workerKey b.fn.toSite n)
  if names.isEmpty && held.isEmpty then return (h,aliases)
  let keys := Std.HashMap.ofList (held ++ names)
  let key := fun n =>
    if let some slot := keys[n]? then slot else
    if !n.contains '.' then n else
    let root := n.takeWhile (· != '.')
    keys[root]?.elim n fun slot => slot ++ n.drop root.length
  let path := fun (xs : List String) => match xs with
    | [] => []
    | root :: fields => key root :: fields
  let inputGroups := if roots.isEmpty then groups else
    Source.InputGroups.ofPaths (groups.paths.toList.map fun (slot,xs) => (key slot,path xs))
  -- A named coordinate can refer to a formal renamed with its worker.
  let coordinate := fun (i : Expr) => match i with
    | .name t => Expr.name {t with text := key t.text}
    | .unary op (.name t) => .unary op (.name {t with text := key t.text})
    | _ => i
  let param := fun (p : Logical.Parameter) => {p with
    name := key p.name, ty := mapAnchors p.ty key, inputPath := path p.inputPath
    opening? := p.opening?.map fun r => {r with
      target.text := key r.target.text, items := r.items.map fun (i,fs) => (coordinate i,fs)}}
  let d := h.declaration.withFrame (frame.relabel key)
  let aliases := aliases.map fun (n,path) => (n,{path with root := keys.getD (SourceSlots.operandLabel path.root) path.root})
  return ({h with declaration := {d with sourceSlots := names.map Prod.swap ++ d.sourceSlots}
                  inputGroups, inputs := h.inputs.map param, outputs := h.outputs.map param, failure := h.failure.map key},aliases)

/-- A public worker label can also name a capture. Keep the private
    role distinct for lenders and expose its label to named calls. -/
def writtenLabels (h : Logical.Header) (c : Callable) (captures : List Capture) : Callable :=
  if h.declaration.sourceSlots.isEmpty then c else
    let held := Std.HashSet.ofList (captures.map (·.name))
    let (aliases,names) := h.declaration.sourceSlots.partition fun slot => held.contains slot.2
    let labels := Std.HashMap.ofList names
    let frame := c.frame.relabel fun slot => labels.getD slot slot
    let logical := if aliases.isEmpty then frame.logical else frame.logical.map fun l =>
      let paths := aliases.map fun (slot,label) => (slot,[label])
      {l with inputPaths? := some (paths ++ l.inputPaths?.getD [])}
    {c with frame := {frame with logical}}

private def Binding.written (b : Binding) : Thunk Logical.WorkerNames :=
  .mk fun _ => Logical.workerNames (b.params.push (b.fn.toSite.token "<eof>"))

private def Binding.roleOperands (b : Binding) (written := b.written) :=
  if b.selection?.isSome then [b.key] else written.get.roles

/-- A heading supplied in one syntax argument binds its inputs in
    the receiving worker. Supplying only the keyword leaves each role
    in its own scope. -/
private def Binding.issuedInput (b : Binding) (calls : Callables) (t : Token) :=
  b.fn.line == t.line && (calls.bodySites[t.line-1]?).any fun row =>
    -- Static columns keep their cell's source site. Recover the
    -- heading's indentation from the keyword or its opening token.
    let anchor := if b.fn.sourceLine == t.line then b.fn else b.params[0]?.getD b.fn
    let column := fun i => row.column (anchor.sourceColumn + i - anchor.column)
    anchor.sourceLine == t.line && column b.fn.column == column t.column

private structure Supplier where
  owner : WorkerOwner
  issued : Bool
  parameter : Bool

private def workerSlots (calls : Callables) (site : Site) (owners : List WorkerOwner)
    (label slot : String) (supplied? : Option Supplier) (outer : List (WorkerOwner × WorkerSlot)) :=
  let owners := supplied?.elim owners fun ⟨owner,issued,parameter⟩ =>
    -- A literal argument may fill an unbound name in the receiving
    -- fragment. A forwarded default stays private to its supplier.
    let bare : Option WorkerOwner := do
      let row ← calls.bodySites[site.line-1]?
      let writer := WorkerOwner.statement (← row.statement?)
      guard (writer != owner && (issued || !parameter))
      -- Follow the same supplier through shadowing. A distinct
      -- enclosing input already belongs to the writer.
      if let some prior := calls.workerBinding? writer label then
        guard ((calls.workerBinding? owner label).any (·.place == prior.place))
      guard (issued || (!row.caller.contains label && !row.caller.contains ("`" ++ label ++ "`")))
      return writer
    owner :: bare.toList
  -- A caller-supplied binder leaves the fragment's private role in
  -- scope. Apply the same rule to the header's lenders and the body.
  let owners := if outer.isEmpty then owners else owners.filter fun owner =>
    -- The first entry for a place identifies its supplier.
    !(outer.lookup owner).any fun input =>
      privateName input.place &&
        (outer.find? (·.2.place == input.place)).any (·.1 == owner)
  owners.map fun owner => (owner,WorkerSlot.mk slot site.line)

private def Binding.supplier? (b : Binding) (calls : Callables) (owners : List WorkerOwner) (t : Token) :
    Option Supplier := do
  let author ← calls.fragment? t.toSite
  let owner := WorkerOwner.statement author.definition
  guard (owners != [owner])
  let row ← calls.bodySites[t.sourceLine-1]?
  if owners.head? == some owner && t.sourceLine == t.line && (row.token t.sourceColumn matches .literal) then
    guard (owners.tail.any fun other => (calls.workerBinding? other t.operandName.unquoted.text).isSome)
  return ⟨owner,b.issuedInput calls t,author.parameter⟩

/-- Resolve written lenders while braces and supplier marks are still
    distinct. Preserve caller roots that share a private worker label. -/
private def Binding.resolveLenders (b : Binding) (calls : Callables) (written : Thunk Logical.WorkerNames)
    (inherited : Thunk (List Token)) :
    Core.Result (Binding × List (String × String)) := do
  let lenders := written.get.lenders
  if lenders.isEmpty || (calls.workerOwners b.fn.toSite).isEmpty then return (b,[])
  let site := b.fn.toSite
  let owners := calls.workerScopes site
  let mut privateLabels : Std.HashSet String := {}
  let mut slots : Std.HashMap String (List (WorkerOwner × WorkerSlot)) := {}
  for t in inherited.get ++ b.roleOperands written do
    let name := t.operandName.unquoted.text
    let supplier := (calls.fragment? t.toSite).map (fun a => WorkerOwner.statement a.definition)
    let outer := if supplier.isNone then calls.workerFormals.getD name [] else []
    let roles := workerSlots calls site owners name name (b.supplier? calls owners t) outer
    slots := slots.insert name roles
    if let some alias := calls.workerAlias? t then slots := slots.insert alias roles
    if supplier.isSome then privateLabels := privateLabels.insert name
  let targets := {calls with workerFormals := slots}
  let mut params := b.params
  let mut held := []
  for i in lenders do
    let t := params[i]!
    let key := t.unquoted.text
    let operand := (targets.workerToken t).placeKey
    unless targets.placeVisible operand.unquoted || calls.placeVisible operand.unquoted do
      throw s!"unknown borrow source '{key}'"
    let outside := (calls.fragment? t.toSite).all fun a =>
      t.placeKey.unquoted.text == key && !targets.workerInput a.definition key
    if privateLabels.contains key && outside then
      let stem := Identifier.privatePrefix ++ "lender_"
      let path := (Logical.signatureAt params i).1.text
      held := (stem ++ path,path) :: held
      params := params.set! i {t with text := stem ++ t.unquoted.text,role := .ordinary}
    else if privateLabels.contains t.operandName.unquoted.text || (t.role matches .privateWord _ (some _)) then
      params := params.set! i operand
  return ({b with params},held)

def Binding.header (b : Binding) (origin : String) (site : Source.Line) (calls : Callables)
    (typeName? : Option TypeLookup) (defaults : PlaceTypes) (parent : LogicalExits) (ty? : Option String) (env : Option Environment)
    (worker : String) : Core.Result (Logical.Header × List (String × NamedPlace)) := do
  let written := b.written
  let inherited := Thunk.mk fun _ => b.contractRoles calls parent.headers written.get
  let (b,held) ← if calls.bodySites.isEmpty then pure (b,[]) else b.resolveLenders calls written inherited
  let enclose := fun h : Logical.Header =>
    let (h,aliases) := scopedHeader b calls {h with headers := parent.headers} written inherited held
    let inputGroups := h.visibleInputs parent.inputGroups
    ({h with inputGroups},aliases)
  let defaultsAt := fun (d : PlaceTypes) => do
    if d.inputOpenings.isEmpty && (calls.workerOwners b.fn.toSite).isEmpty then return d
    let mut selected := d
    for t in b.roleOperands written do
      let name := t.operandName.unquoted.text
      if let some author := calls.fragment? t.toSite then
        if let some issuer := d.issuer? then
          let receiver? := if b.issuedInput calls t then calls.bodySites[b.fn.line-1]?.bind (·.statement?) else none
          if let some (_,source) ← Logical.roleSupplier? name author.definition receiver? issuer.roles? then
            selected := Logical.bindRole source selected name
      let openings := selected.inputOpenings.modify name fun r => {r with target := t.toSite.forwarded r.target.text}
      selected := {selected with inputOpenings := openings}
    return selected
  let mut scope := {parent.headers with defaults := ← defaultsAt parent.headers.defaults}
  if let some e := env then
    if b.params.isEmpty then return enclose (e.header site worker)
    if b.params[0]!.text == "=>" then
      return enclose (e.header site worker (some (b.params.extract 1 b.params.size)))
    if let some arrow := b.params.findIdx? (·.text == "=>") then
      let h ← Logical.provisionalHeader origin scope b.fn (b.params.extract 0 (arrow+1))
      scope := e.expressionScope scope (h.inputs.map (·.name))
  let h ← if let some selection := b.selection? then do
      let some ty := selection.regionType? <|> ty?.bind calls.residentType? | site.problem s!"expected indexed storage '{selection.store}'"
      let defaults := {defaults with named := defaults.named.insert (symbolText b.key) ty}
      let parse := residentHeader b.fn site.file (← defaultsAt defaults) worker
      pure (← Pass.finish parse {path := origin,tokens := b.params,typeName?}).1
    else Logical.localHeader origin site.file scope b.fn worker b.params typeName?
  return enclose {h with declaration := calls.nominals.declaration h.declaration h.resolved}

/-- Static shadowing and closure capture use the same label and slot
    for each formal, group root, private alias and opened field. -/
private def foldWorkerRoles (calls : Callables) (site : Site) (h : Logical.Header)
    (shapes : RecordShapes) (aliases : List (String × NamedPlace))
    (bind : α → String → String → Option WorkerOwner → α) (init : α) : α := Id.run do
  let formals := h.declaration.procedure.get!.frame.formals
  let labels := Std.HashMap.ofList h.declaration.sourceSlots
  let add := fun acc slot => bind acc (labels.getD slot slot) slot none
  let mut names := formals.foldl (fun m f => add m f.name) init
  for p in h.inputs do
    if let some root := p.inputPath.head? then names := add names root
  for (key,_) in aliases do names := add names key
  let openings := h.bindings
  if openings.isEmpty then return names
  let types := Std.HashMap.ofList (formals.map fun f => (f.name,f.type.getD "word"))
  for b in openings do
    -- Only the opened names are needed here. Follow each element type
    -- without evaluating its coordinate or retaining the resulting path.
    let indices := b.items.map fun _ => PlaceIndex.literal 0
    let .ok fields := b.resolve calls shapes types {} b.path indices | continue
    for (key,_) in fields do
      let label := key.operandName.text
      let owner? := (calls.fragment? key.toSite).map (fun a => WorkerOwner.statement a.definition)
      let slot := if owner?.isSome then workerKey site label else key.text
      names := bind names label slot owner?
  return names

/-- A supplied keyword has no authority over an explicit role. -/
private def Binding.suppliers (b : Binding) (calls : Callables) (owners : List WorkerOwner) (operands : List Token) :=
  operands.filterMap fun t => do
    let supplier ← b.supplier? calls owners t
    return (t.operandName.unquoted.text,supplier)

/-- Project the selected contract in its own scope before a surrounding
    column can replace an implicit input or opened field. -/
def inheritedRoles (parent : Logical.Header) (calls : Callables) (shapes : RecordShapes)
    (codes : Codes) (row : Array Token) : List (String × String) := Id.run do
  let typeName? := calls.typeName? (Dimension.declared codes)
  let pos := if Logical.Layout.Line.word row 0 "using" && Logical.Layout.Line.usingBlock row then
      Logical.Layout.Line.usingName row 0 else 0
  let .ok b _ := binding {path := "", tokens := row, pos, typeName?} | return []
  let site := parent.declaration.header
  let .ok env := b.spec.mapM (Environment.resolve calls site · "worker" calls.parameters) | return []
  let .ok (h,aliases) := b.header "" site calls typeName? parent.headers.defaults parent.exits none env "worker" | return []
  let site := b.fn.toSite
  let owners := calls.workerScopes site
  let supplied := b.suppliers calls owners b.roleOperands
  let add := fun names label slot (_ : Option WorkerOwner) =>
    if (supplied.lookup label).any (fun a => !a.issued && some a.owner != owners.head?) then names else (label,slot) :: names
  return foldWorkerRoles calls site h shapes aliases add []

/-- Formals and fields opened by the signature are worker names.
    Captures and caller aliases stay in their own lexical scopes. -/
def workerCalls (calls : Callables) (b : Binding) (h : Logical.Header) (shapes : RecordShapes)
    (shadow : String → Bool) (aliases : List (String × NamedPlace)) : Callables := Id.run do
  let site := b.fn.toSite
  let owners := calls.workerScopes site
  if owners.isEmpty then
    return {calls with workerFormals := calls.workerFormals.filter (fun name _ => !shadow name)}
  let operands := b.roleOperands
  let supplied := b.suppliers calls owners operands
  let place := fun (names : Std.HashMap String (List (WorkerOwner × WorkerSlot))) label slot (opening? : Option WorkerOwner) =>
    let supplied? := supplied.lookup label
    -- An inherited opening is a worker input even if its signature
    -- was selected in a different fragment.
    let owners := opening?.elim owners fun owner =>
      if owners.contains owner then owners else owner :: owners
    let prior := names.getD label []
    let given := !prior.isEmpty && label == slot && operands.any (·.operandName.unquoted.text == label)
    let roles := workerSlots calls site owners label slot supplied? (if given then prior else [])
    names.insert label (roles ++ prior.filter (·.2.place != slot))
  let mut names := foldWorkerRoles calls site h shapes aliases place calls.workerFormals
  for t in operands do
    let name := t.operandName.unquoted.text
    if let some alias := calls.workerAlias? t then
      if let some bindings := names[name]? then names := names.insert alias bindings
    else if shadow name && (calls.fragment? t.toSite).isNone then
      -- A caller-supplied binder and a private place can have the
      -- same label. Ranges in this fragment can still select its place.
      let some row := calls.bodySites[site.line-1]? | continue
      let some id := row.statement? | continue
      let some key := DeclarationFamily.roleAlias? row.input? name | continue
      if let some parent := calls.workerBinding? (.statement id) name then
        unless (calls.workerBinding? (.statement id) key).any (·.line == parent.line) do continue
      names := names.insert key ((.statement id,⟨key,site.line⟩) :: names.getD key [])
  return {calls with workerFormals := names}

structure Enclosing where
  visible : Array String
  bindings : Std.HashMap String String
  path : String → String
  fields : NamedPlaces
  projected : Std.HashMap String String
  types : Std.HashMap String String
  shapes : RecordShapes
  calls : Std.HashMap String LocalCall

structure Candidates where
  all : Array Capture := #[]
  groups : Array Capture := #[]
  ordered : Bool := false

/-- Direct captures need a stable order only when the worker uses them. -/
def Candidates.inOrder (cs : Candidates) (xs : Array Capture) : List Capture :=
  (if cs.ordered then xs else xs.qsort fun a b => a.name < b.name).toList

structure Inputs where
  visible : Std.HashSet String
  captures : Candidates
  outer : Std.HashSet String
  calls : Std.HashMap String LocalCall
  fields : List (String × NamedPlace)
  projections : Std.HashMap String String

def captureTypes (types : Std.HashMap String String) (captures : Array Capture) :=
  captures.foldl (fun ts c => ts.insert c.name c.ty) types

/-- A group has one identity across aliases. Its lifted frame keeps
    the declared state. -/
def Binding.groups? (b : Binding) (s : Callables) (entry : List Source.Field) : Option (List Capture) :=
  if s.frames.isEmpty || b.spec.isSome || b.moveAll then none else some <| entry.filterMap fun f => do
    let .group n := f | none
    let (g,state) ← s.frame? n
    let key := "%" ++ g.key
    return ⟨key,key,key ++ state.elim "" ("." ++ ·),.read⟩

/-- Imported members keep their declared brand even when used by name.
    Stored and moving workers capture individual values. Within the
    declaring file a worker can borrow a member on its own. -/
def Candidates.modes (cs : Candidates) (s : Callables) (file : Option String)
    (used : Std.HashMap String CallMode) : Std.HashMap String CallMode := Id.run do
  if cs.groups.isEmpty || used.isEmpty then return used
  let owners := cs.groups.filterMap fun c => do
    let (g,_) ← s.frame? c.ty
    let names := if file.any (· != g.origin) then g.exposed else
      if used.contains c.name then g.fields.map (·.name) else []
    guard (!names.isEmpty)
    return (c.name,Analysis.withMembers used.size names id)
  if owners.isEmpty then return used
  let mut modes := used
  for c in cs.all do
    let some mode := used[c.name]? | continue
    let place := SourceSlots.operandLabel c.actual
    if let some (group,_) := owners.find? (·.2 place) then
      modes := (modes.erase c.name).insert group (CallMode.merged modes[group]? mode)
  return modes

/-- Construct the places a child can name. A hidden place can satisfy
    a captured operand, while forwarding uses only visible names.
    Each reader subsequently determines which places the body uses. -/
def Enclosing.inputs (s : Enclosing) (hide : String → Bool) (storage : List String)
    (aliases : List (String × NamedPlace)) (declared? : Option (List Capture)) (stored : Bool) : Inputs := Id.run do
  let bound := Std.HashSet.ofList (aliases.map Prod.fst)
  let shadow := fun key => hide key || !aliases.isEmpty && bound.contains key
  let size := s.visible.size + (declared?.getD []).length
  let grouped := declared?.any fun gs => !gs.isEmpty || s.visible.any (Source.hasMarker · '%')
  let mut captures : Array Capture := .mkEmpty size
  let mut workers := #[]
  let mut outer : Std.HashSet String := .emptyWithCapacity size
  let mut groups := #[]
  let mut renamed := #[]
  for name in (if grouped then s.visible.qsort (· < ·) else s.visible) do
    if shadow name || s.fields.contains name then continue
    let marker := Source.hasMarker name '%'
    if marker && !grouped then continue
    let actual := s.bindings.getD name name
    let some ty := s.types[actual]? |
      if s.calls.contains name then workers := workers.push name
      continue
    -- A public group member and its lexical shadow need distinct slots.
    let key := if grouped && actual != name && actual != SourceSlots.operandName name then
      Identifier.privatePrefix ++ captureName renamed.size (fun k => s.types.contains (Identifier.privatePrefix ++ k))
      else name
    if key != name then renamed := renamed.push (name,NamedPlace.mk ty actual [] [])
    outer := outer.insert key
    let c := Capture.mk key actual (if ty.isEmpty then "word" else ty) .read
    if marker then groups := groups.push c else captures := captures.push c
  for g in declared?.getD [] do
    outer := outer.insert g.name
    groups := groups.push g
  let visible := outer.insertMany workers
  let root := storage.headD ""
  let members := (s.types[root]?).elim [] (fun ty => siblings s.shapes root ty (storage.drop 1))
  let projected := s.projected.toList ++ members.map fun name => (name,name)
  let fields := renamed.toList ++ (s.fields.toList.filter (!shadow ·.1)).map fun (key,path) =>
    (key,captureOwner path s.path storage stored)
  -- Earlier workers can reuse their operands while the same names are visible.
  let direct := !grouped && fields.isEmpty && projected.isEmpty
  let hidden := s.calls.fold (init := #[]) fun hidden _ call =>
    call.actuals.foldl (fun acc (name,_) =>
      if direct && s.bindings.isEmpty && outer.contains name then acc else acc.push name) hidden
  if direct && hidden.isEmpty then
    return ⟨visible,{all := captures},outer,s.calls,aliases,{}⟩
  -- Give aliases and shadowed backing places stable lexical identities.
  unless grouped do captures := captures.qsort fun a b => a.name < b.name
  let mut names : Std.HashMap String String := .emptyWithCapacity size
  for c in captures ++ groups do names := names.insert c.actual c.name
  for actual in hidden.toList ++ fields.flatMap (·.2.inputs) ++ projected.map Prod.snd do
    unless names.contains actual do
      -- A lexical worker can pass the receiver on to another worker.
      -- Preserve that identity for any stored function further inside.
      let name := if actual == Environment.receiverSlot then actual else
        Identifier.privatePrefix ++ "capture" ++ toString captures.size
      names := names.insert actual name
      outer := outer.insert name
      captures := captures.push ⟨name,actual,(s.shapes.placeType? s.types actual).get!,.read⟩
  let mut calls := {}
  for (f,call) in s.calls do
    let actuals := call.actuals.map fun (name,mode) => (SourceSlots.operandName (names.get! name),mode)
    calls := calls.insert f {call with actuals}
  let fields := fields.map fun (key,path) => (key,path.capture names.get!)
  let mut projections := {}
  for (member,actual) in projected do
    let root :: fields := member.splitOn "." | continue
    let some parent := names[root]? | continue
    outer := outer.erase parent
    projections := projections.insert (".".intercalate (parent::fields)) (names.get! actual)
  -- Groups expand after all individual captures, keeping their read-only indices.
  return ⟨visible,⟨captures ++ groups,groups,true⟩,outer,calls,aliases ++ fields,projections⟩

/-- Apply lender types after the worker has identified the places it uses. -/
def borrowedCaptures (refs : List (String × String)) (xs : List Capture) :=
  if refs.isEmpty then xs else
    let addresses := Std.HashMap.ofList refs
    xs.map fun c => {c with ty := addresses.getD (SourceSlots.operandName c.name) c.ty}

/-- A lexical worker that lends a captured value needs its address. Inputs
    that already carry a shared loan keep their descriptor. -/
def Binding.loanInputs? (b : Binding) (calls : Callables) (h : Logical.Header)
    (outer : Std.HashSet String) (types : Std.HashMap String String) :
    Option (List (String × String) × Std.HashMap String CallMode) := do
  guard (b.spec.isNone && b.selection?.isNone && !outer.isEmpty)
  -- Inferred results and imported descriptors already use storage names.
  let descriptor := fun (ty : String) => ty.startsWith "ref<" || ty.startsWith "slice<"
  let lenders := h.declaration.procedure.get!.frame.entry.flatMap fun field => Id.run do
    let .slot f := field | return []
    let some ty := f.type | return []
    unless !f.live && ty.contains '@' do return []
    let .ok (ty,some origins) := Frontend.Header.annotation f.name ty | return []
    unless descriptor ty || (calls.storageType? ty).any (fun t => t matches .ref _ | .slice _) do return []
    return (origins.roots.map SourceSlots.operandLabel).filter outer.contains
  guard (!lenders.isEmpty)
  let uses := Std.HashMap.ofList (lenders.map (·,CallMode.read))
  let addresses := lenders.filterMap fun name => do
    let slot := SourceSlots.operandName name
    let ty ← types[slot]?
    guard (!descriptor ty && (calls.storageType? ty).any fun t => t.owns || t.isScalar)
    return (slot,"ref<" ++ ty ++ ">")
  return (addresses,uses)

/-- A shared receiver can pass scalar values to a lifted worker. A loan
    from the receiver or a resident aggregate needs the receiver itself. -/
def Environment.projects (e : Environment) (shapes : RecordShapes) (xs : List Capture) : Bool :=
  let self := e.self.name
  let lent := fun (f : Source.Formal) => f.name != self && f.type.any fun ty =>
    ty.contains '@' && ((Frontend.Header.annotation f.name ty).toOption.bind Prod.snd).any (Core.LoanOrigin.contains self)
  e.shared && (xs.any (fun c => !shapes.isScalar c.ty) ||
    e.call.frame.entry.any fun | .slot f => lent f | _ => false)

/-- Resolve each captured place through its stored field. -/
def Inputs.onReceiver (s : Inputs) (env : Environment) (xs : List Capture)
    (h : Logical.Header) (site : Site) : Inputs × Logical.Header := Id.run do
  let self := env.self
  let receiver := Environment.receiverSlot
  let frame := h.declaration.procedure.get!.frame
  let anchor := if frame.formals.any (·.name == self.name) then id else
    fun n => if n == self.name then receiver else n
  let bind := fun ty => mapAnchors ty anchor
  let frame := TypeNames.mapFrame frame bind bind
  let retain := fun (e : Source.Exit) => if e.inheritEntry then e else {e with fields := receiver :: e.fields}
  let frame := {frame with entry := .slot {self with name := receiver} :: frame.entry,
                            ok := retain frame.ok, err := retain frame.err}
  let aliases := xs.zipWith (fun c field =>
    (c.name,NamedPlace.mk c.ty receiver [site.token field.name] [])) (receiverFields xs)
  let paths := Std.HashMap.ofList aliases
  let actual := fun n => (paths[SourceSlots.operandLabel n]?).elim n NamedPlace.spelling
  let fields := s.fields.map fun (key,path) =>
    let resolved := path.capture actual
    (key,match paths[path.root]? with
      | some slot => {resolved with root := slot.root, fields := slot.fields ++ path.fields}
      | none => resolved)
  let calls := s.calls.map fun _ call =>
    {call with actuals := call.actuals.map fun (n,m) => (actual n,m)}
  let projections := s.projections.map fun _ n => actual n
  let inputs := {s with captures := {},outer := {},calls,fields := aliases ++ fields,projections}
  let receiverInput : Logical.Parameter := {name := receiver,ty := self.type.get!}
  return (inputs,{h with declaration := h.declaration.withFrame frame, inputs := receiverInput :: h.inputs})

/-- Convert the inferred enclosing operands into a region driver with the
    worker's original exits. The resident itself remains live on both. -/
def atAddress (site : Source.Line) (driver target : String) (f : Source.Signature) : Source.Declaration := Id.run do
  let .slot item :: rest := f.entry | panic! "missing resident parameter"
  let entry := .slot {item with type := some "word", mode := .read} :: rest
  let rename := fun (part : String) => if part.startsWith (item.name ++ ":") then item.name else part
  let fixExit := fun (e : Source.Exit) => {e with fields := e.fields.map rename}
  let frame := {f with entry, ok := fixExit f.ok, err := fixExit f.err}
  let d := Source.Declaration.worker site driver frame #[]
  let words := ["private","extern","region","proc",driver,"=","edit","-","via",target] ++ d.header.words.drop 3
  return {d with header := {d.header with content := .text words}}

end Vive.Surface.Frame.Closure
