-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Editor.Surface
import Vive.Surface.Driver.AuthoredFrames
import Vive.Source.Comments
import Vive.Source.Headers.Render
import Vive.Compiler.Load
import Vive.Core.DebugInfo

namespace Vive.Editor

open Lean.Lsp (Location Position Range)
open Surface (Token)

private abbrev Spellings := Std.HashMap String (Token × Bool)

/-- Prefer an explicit declaration to an earlier use of the same spelling. -/
private def remember (names : Spellings) (t : Token) (typed : Bool) (word := t) : Spellings :=
  if !startsName word.text then names else
    let key := word.unquoted.text
    match names[key]? with
    | some (_,explicit) => if typed && !explicit then names.insert key (t,typed) else names
    | none => names.insert key (t,typed)

/-- Keep the role of a scalar layout before discarding the type punctuation. -/
private def typeToken (ts : Array Token) (j : Nat) (t : Token) :=
  if j ≥ 2 && ts[j-1]!.text == "<" &&
      (Core.TypeExpr.packed? ts[j-2]!.unquoted.text [.app t.unquoted.text []]).isSome then
    {t with role := .intrinsic}
  else t

/-- In a header or vacant declaration a name after @ still refers
    to a place. Generic arguments belong to the type. -/
@[specialize] private def declarations (ts : Array Token) (first stop : Nat)
    (names : Spellings := {}) (types : Array Token := #[])
    (expand : Token → Bool → Token := fun t _ => t) := Id.run do
  let mut names := names
  let mut types := types
  let mut depth := 0
  let mut annotation := false
  for j in [first:stop] do
    let original := ts[j]!
    let label := ts[j+1]?.any (·.text == ":")
    let t := expand original label
    match t.text with
    | "<" | "[" => depth := depth+1
    | ">" | "]" => depth := depth-1
    | ">>" => depth := depth-2
    | ":" => annotation := true
    | "@" => annotation := false
    | _ =>
      if startsName t.text then
        if annotation || depth != 0 then
          types := types.push (typeToken ts j t)
          annotation := ts[j+1]?.any (·.text == ".")
        else names := remember names original label t
  return (names,types)

private def Document.headerSites (doc : Document) (line column : Nat) :=
  let (ts,_) := Surface.Authoring.continuedRow doc.rows (line-1)
  let first := Analysis.partitionPoint ts (fun t => t.line == line && t.column < column)
  let stop := (Surface.Frame.Logical.bodyMarker? ts).getD ts.size
  let (names,types) := declarations ts first stop
  let core := names.contains "core" && (Source.Headers.coreBody? (ts.push (ts.back!.toSite.token "<eof>"))).isSome
  (stop,names,types,core)

private structure CallLabels where
  symbol : Symbol
  fields : Analysis.NameIndex (Option Source.Formal)

/-- In `value: value`, the label selects the callee's formal. The
    second name can declare a fresh destination in the caller. -/
private def Index.labelScope? (i : Index) (bounds : Range) (selected : Token → Option Callee)
    (worker : Option Symbol) (t : Token) : Option CallLabels := do
  let site ← if t.text == "(" then i.doc.openCall (i.doc.stop t) else i.doc.bareCall t
  guard (contains bounds (i.doc.start site.callee))
  let callee ← selected site.callee <|> i.resolveCall? site.callee site.name
  -- Repeated fragment applications share a declaration site. Read the
  -- worker for this application when indexing its calls.
  let callee ← match worker with
    | none => some callee
    | some s => if callee.symbol.location == s.location then some {callee with symbol := s} else none
  let c ← callee.frame? i.calls
  let labels := Surface.Frame.inputLabels c.frame.logical
  let fields := Analysis.NameIndex.first (fun f => Surface.Frame.inputLabel labels f.name) c.frame.formals
  return ⟨callee.symbol,fields⟩

private def Index.formalLabel (i : Index) (owner : Symbol) (key : String) (f : Source.Formal) : Symbol :=
  let root := key.takeWhile (· != '.')
  let location := match owner.formalSites.get[root]? with
    | some (loc,true) => some loc
    | other => (i.supplied? owner).bind (·.places[root]?) <|> other.map Prod.fst
  let detail := f.type.elim key fun ty => key ++ ": " ++ Surface.Frame.TypeNames.resolve i.typeNames ty
  -- A body place can be shared. Its argument labels select one instance.
  {name := key,kind := .variable,location,worker? := if owner.sharedBody then none else owner.worker?
   callee? := some (owner.worker?.getD owner.target),presentation := .pure {detail}}

open Surface.Frame.Logical in
private def Document.inputStart (d : Document) (ts : Array Token) (stop : Nat) : Nat :=
  let i := argumentStart ts
  if ts[i]?.any (fun t => t.text matches "[" | "open" | "{") ||
      ts[nameIndex ts]?.any (·.text == "{") then
    let first := nameIndex ts
    let (next,name) := Surface.Frame.Template.entry ts first
    let head := (ts.extract 0 first).push name ++ ts.extract next stop
    match prepareHeader d.path head with
    | .ok p => stop - p.tokens.size + argumentStart p.tokens
    | .error _ => i
  else i

open Surface.Frame.Logical in
/-- An input supplied by a signature belongs to its use in this header.
    Only an explicit name shadows earlier bindings at the declaration site. -/
private def Document.scopedSite? (d : Document) (ts : Array Token) (body : Nat) (header : Spellings)
    (x : Source.ScopedPlace) : Option (Token × Token × Bool) := do
  let signature := fun j => (ts[j]!,ts[j+(signatureAt ts j).2]!,false)
  let j := Analysis.partitionPoint ts fun t => t.line < x.site.1 || (t.line == x.site.1 && t.column < x.site.2)
  let t ← ts[j]?
  if x.projectionType?.isNone then return (t,t,true)
  if j < body then
    if j > 0 && ts[j-1]!.text == ".." then return signature j
    let arg := d.inputStart ts body
    if ts[arg]?.any (·.text == ":") then return signature (arg+1)
    if x.site.1 < ts[0]!.line then
      let (formal,_) ← header[SourceSlots.operandLabel x.slot]?
      return (formal,formal,false)
  if t.unquoted.text == x.name then return (t,t,true)
  if t.text != ".." then
    let reader := placeBinding (Surface.expression 1)
    if let some (b,_) := (reader.finish {path := d.path,tokens := ts,pos := j}).toOption then
      if let .fields [] (some gap) := b.names then return (gap,gap,false)
  return (t,t,false)

private def typedPlace (types : Surface.Frame.TypeNames) (name : String)
    (site : Location) (ty : Core.Ty) (spelling := name) : Symbol :=
  let presentation : Thunk Presentation := .mk fun _ =>
    {detail := spelling ++ ": " ++ Surface.Frame.TypeNames.resolve types ty.spelling}
  ({name,kind := .variable,location := some site,presentation} : Symbol).withPlace ty

private def Document.formalSites (doc : Document) (after : Token) :=
  (doc.headerSites after.line (after.column+1)).2.1.map fun _ (t,typed) => (doc.atToken t,typed)

def Document.frameSymbol (doc : Document) (name : String) (ts : Token × Token)
    (target : String) (sig : Thunk Surface.Driver.SignatureInfo) : Symbol :=
  {doc.symbolAt name ts .function "" with target,formalSites := doc.formalSites ts.2}.signature sig

/-- Keep the lazy indexes shared. Inlining their construction at a
    single lookup site rebuilds them on every iteration of its loop. -/
@[noinline] private def memoize (build : Unit → α) : Thunk α := .mk build

/-- Inner bindings shadow outer ones until the end of their branch.
    Explicit call labels take precedence over both. -/
private def Index.scopedSlots (idx : Index) (p : Core.Proc) (ts : Array Token)
    (body : Nat) (header : Spellings) (inputs : Option InputSites) (lifted : Bool)
    (fragment? : Option Source.ScopedPlace := none) (boundFields := false) : Array Binding := Id.run do
  -- Install an opening with its declaring worker. Reinstalling it in
  -- the body would shadow the fields of a nested worker.
  let opened? (x : Source.ScopedPlace) : Option Source.ScopedPlace := do
    guard x.projectionType?.isSome
    let name := Surface.Frame.Closure.workerLabel x.name
    guard (name != x.name)
    return {x with name}
  let xs := idx.lowered.get.places.getD (p.origin,p.sourceName) []
  let places := fragment?.elim xs fun owner => xs.filterMap opened? ++ [owner]
  if places.isEmpty then return #[]
  let slots := memoize fun _ => Std.HashMap.ofList (p.slots.map fun s => (s.name,s.ty))
  let awaits := Std.HashMap.ofList (p.sourceSlots.filter (·.2.startsWith "await "))
  let calls := {idx.calls with parameters := p.params}
  let types := idx.typeNames
  let mut out := #[]
  for x in places do
    -- The enclosing procedure already bound the nested workers.
    let hidden := Identifier.privateName x.name
    if x.call?.isSome && (lifted || hidden != fragment?.isSome) then continue
    let opened := if lifted && hidden then opened? x else none
    if boundFields && opened.isSome then continue
    let x := opened.getD x
    let some (t,last,explicit) := idx.doc.scopedSite? ts body header x | continue
    let start := (Surface.Site.atPosition x.start.1 x.start.2).token ""
    let stop := (Surface.Site.atPosition x.stop.1 x.stop.2).token ""
    let name := if hidden && explicit && (lifted || fragment?.isSome) then t.unquoted.text else x.name
    let sym? : Option Symbol := do
      if let some (keyword,frame) := x.call? then
        let name := SourceSlots.operandLabel name
        let c : Surface.Frame.Callable := {
          modulePath := some idx.doc.path, origin := ⟨keyword.1,.text [],some idx.doc.path,keyword.2⟩,
          lexical := true, typeParams := [],frame}
        let s := idx.doc.frameSymbol name (t,last) x.slot (Surface.Driver.frameSignatureInfo calls name (shownWorker c) types)
        let formalSites := inputs.elim s.formalSites fun info => Thunk.mk fun _ =>
          (info.localFields keyword frame).fold (init := s.formalSites.get) fun m key loc => m.insert key (loc,true)
        let id := if fragment?.isSome then p.name else x.slot
        return {s with lexical? := some c,worker? := some id,formalSites}
      let ty? := match x.projectionType? with
        | some t => calls.storageType? t
        | none => slots.get[x.slot]?
      let ty ← ty?
      return match if x.projectionType?.isSome then none else awaits[x.slot]? with
        | some expr => idx.doc.symbolAt name (t,last) .variable s!"Use '{expr}' exactly once on each path."
        | none =>
          let spelling := if explicit && t.unquoted.text == name then t.text else name
          typedPlace types name (idx.doc.atSpan (t,last)) ty spelling
    let some sym := sym? | continue
    let sym := if fragment?.isSome && x.projectionType?.isSome then {sym with worker? := some p.name} else sym
    if let some c := sym.lexical? then
      let names := Surface.Frame.inputLabels c.frame.logical
      let body : Range := ⟨idx.doc.stop t,idx.doc.start start⟩
      let mut grouped := ""
      for field in c.frame.formals do
        let name := Surface.Frame.inputLabel names field.name
        let s := {idx.formalLabel sym name field with callee? := none}
        let some loc := s.location | continue
        let scope := if (idx.localKind? .interface loc.range.start name).isSome then
          {body with start := loc.range.end} else body
        -- A qualified group has no slot of its own. Bind its root
        -- so a fragment placeholder can name the whole input.
        if fragment?.isSome && name.contains '.' then
          let root := name.takeWhile (· != '.')
          if grouped != root then
            grouped := root
            let group := {s with name := root, target := root, presentation := .pure {detail := root}}
            out := out.push ⟨group,scope⟩
        let ty := field.type.bind fun key => calls.storageType? key
        out := out.push ⟨ty.elim s s.withPlace,scope⟩
    -- The initializer still sees the outer binding. Only the name
    -- being declared and the uses after initialization select this slot.
    if explicit then out := out.push ⟨sym,sym.range⟩
    out := out.push ⟨sym,idx.doc.span (start,stop)⟩
  return out

/-- Structured bodies end on a dedent outside parentheses. A raw
    procedure has an explicit end and can use unindented instructions. -/
private def Document.frameIndent? (doc : Document) (line : Nat) : Option Nat := do
  let row := doc.row line
  if row[Surface.Frame.Logical.nameIndex row - 1]?.any (·.text == "proc") then
    let text : Substring := ⟨doc.map.source,⟨(doc.map.origin (line-1)).byte⟩,⟨(doc.map.origin line).byte⟩⟩
    guard (Source.structuredSlots (Source.lineTokens text))
  return (← row[0]?).column

private def Document.parameters (doc : Document) (locals : Bindings) (params : List String) (scope : Range)
    (types : Array Token) (fallback : String → Option Token := fun _ => none) : Bindings :=
  params.foldl (fun (bs : Bindings) n =>
    match types.find? (fun t => t.unquoted.text == n && scope.start ≤ doc.start t) <|> fallback n with
    | some t => bs.push ⟨doc.symbol t .typeParameter n,scope⟩
    | none => bs) locals

/-- Distinguish type uses from same-named places and procedures. -/
private def Index.annotate (i : Index) (types : Array Token) (names : Bindings) (family : Symbols := {}) : Index :=
  let (sites,unbound) := Id.run do
    let mut sites := #[]
    let mut unbound := i.builtinSites
    for t in types do
      let word := t.unquoted.text
      if t.isIntrinsic then
        unbound := unbound.insert (i.doc.start t)
        continue
      unless names.contains word || family.contains word || i.globals[word]?.any (·.kind == .function) do continue
      let p := i.doc.start t
      let row := i.doc.row t.line
      let key := (i.doc.nameAt t word row).1
      let next := if i.codes.isEmpty then row[Analysis.partitionPoint row (·.column ≤ t.column)]?
        else i.codes.tokens[i.codes.next (i.codes.offset t)]?
      let dot := next.any (·.text == ".")
      if !dot && (i.visible? p key).any (fun s => s.kind == .typeParameter || s.kind == .interface) then continue
      let alias := if dot then i.localKind? .module p key else none
      let sym := alias <|> i.localKind? .typeParameter p key <|>
        i.hiddenTypes[key]? <|> (i.globals[key]?).filter (·.kind != .function)
      if let some s := sym then
        sites := sites.push ({symbol := {s with name := key}, scope := ⟨p,i.doc.stop t⟩} : Binding)
      else unbound := unbound.insert p
    return (sites,unbound)
  {i with sites := .pure ⟨sites.foldl Bindings.push i.locals,i.computed,unbound⟩}

/-- A byte order argument belongs to a layout only with a subscript. -/
private def Document.orderedIndex (doc : Document) (t : Token) : Bool :=
  if (Surface.Frame.PackedLayout.parse? t.unquoted.text true).isNone then false else
  let (tokens,_) := Surface.Authoring.continuedRow doc.rows (t.line-1)
  let pos := Analysis.partitionPoint tokens (fun u => u.line == t.line && u.column ≤ t.column)
  let args := Surface.Parser.parens (Surface.expression 1)
  (args.finish {path := doc.path,tokens,pos}).toOption.any fun (xs,c) =>
    xs.size == 1 && tokens[c.pos]?.any (·.text == "[")

/-- The qualifier of a call can also name a type or a record slot.
    Use the lexical bindings, including branch locals, at the call site. -/
private def Index.qualifiers (i : Index) (p : Core.Proc) (header : Spellings)
    (pairs : Array (Token × Token)) (grouped : Bool) : Index :=
  let (sites,builtins) := Id.run do
    let mut sites : Array Binding := #[]
    let mut builtins := i.builtinSites
    for (owner,member) in pairs do
      let key := owner.unquoted.text
      let selector := member.unquoted.text
      let name := key ++ "." ++ selector
      let target := i.globals[name]?
      let endpoint := Surface.NumericMember.named? selector
      let scalar := member.text == "from_bits" || (endpoint.isSome && (Core.primitiveConversion key || p.params.contains key))
      let wire := !i.calls.byteLayouts.isEmpty && (selector == "extent" || i.syntaxSites.get.contains (i.doc.stop owner))
      if grouped && !i.doc.isCallee member &&
          !(i.syntaxSites.get.contains (i.doc.stop owner) || i.syntaxSites.get.contains (i.doc.stop member)) then
        let (label,start) := i.doc.nameAt member
        if let some input := i.localKind? .variable start label then
          sites := Source.foldPrefixes label '.' sites fun stop xs =>
            xs.push ⟨{input with name := label.extract 0 stop},⟨start,i.doc.stop owner⟩⟩
          continue
      unless scalar || target.isSome || wire do continue
      let pos := i.doc.start owner
      let slot := (i.visible? pos key).filter (·.kind == .variable)
      let live (name : String) (s : Symbol) := header.contains name ||
        (Surface.Authoring.continuedRow i.doc.rows s.range.start.line).2 ≤ pos.line
      if wire && (selector != "extent" || !i.doc.isCallee member) then
        let (layout,start) := i.doc.nameAt owner
        if let some s := i.hiddenTypes[layout]? <|> i.globals[layout]? then
          if i.calls.byteLayouts.contains s.typeName then
            if selector == "extent" then
              let names := fun n => (i.localKind? .variable pos n).filter (live (n.takeWhile (· != '.')))
              if (i.lookup? names (layout ++ ".extent")).isSome then continue
            sites := sites.push ⟨{s with name := layout},⟨start,i.doc.stop member⟩⟩
            if let some f := i.fields[s.typeName]?.bind (·[selector]?) then
              sites := sites.push ⟨{f with name := layout ++ "." ++ selector},i.doc.span (member,member)⟩
            else builtins := builtins.insert (i.doc.start member)
            continue
      if scalar then
        let place := slot.any (live key)
        let shapes : Surface.Frame.RecordShapes := {procedure? := some ⟨p.name,p.params,p.bounds⟩}
        let builtin := match endpoint with
          | some op => !place && (shapes.scalarEndpoint? i.calls (some owner) key op).isSome && !i.doc.isCallee member
          | none => i.valueOperation member name (fun t ty _ => shapes.encoding? i.calls t ty place)
        if builtin then
          builtins := builtins.insert (i.doc.start member)
          if Core.primitiveConversion key then builtins := builtins.insert pos
          continue
      let some target := target | continue
      unless slot.isSome || p.params.contains key do continue
      let some alias := i.localKind? .module pos key | continue
      let ty? := slot.bind (·.placeType?)
      if ty?.any (fun ty => Surface.Frame.Callables.byteStorage ty &&
          (if i.doc.isCallee member then i.doc.orderedIndex member else builtinByteMember ty selector)) then
        builtins := builtins.insert (i.doc.start member)
        continue
      unless i.doc.isCallee member do
        if let some field := ty?.bind (i.typedField? · selector) <|> i.packetLayout? slot selector then
          sites := sites.push ⟨{field with name},i.doc.span (member,member)⟩
          continue
        let length := i.codes.names.contains name && i.extentReceiver (i.codes.offset member) name
        if target.kind == .function || length || i.calls.frames.contains target.typeName then
          if ty?.isSome && ((Surface.EncodingPart.ofName? selector).isSome ||
              Surface.Frame.descriptorField selector || selector == "stride") then
            builtins := builtins.insert (i.doc.start member)
          continue
      sites := sites.push ⟨alias,i.doc.span (owner,owner)⟩
    return (sites,builtins)
  {i with sites := .pure ⟨sites.foldl Bindings.push i.locals,i.computed,builtins⟩}

private def Index.authored (i : Index) (d : Document) (s : Symbol) (word : Token) (span : Range)
    (resolved := "") :=
  let name := (d.nameAt word).1
  let b : Binding := ⟨s,span⟩
  let ⟨locals,computed,builtins⟩ := i.sites.get
  let computed := computed.alter s.target (fun prior => some ((word,b) :: prior.getD []))
  -- Keep every worker's references above. Definition lookup needs only
  -- the latest function bound at the same written site.
  let locals := if resolved == name then locals else locals.alter name fun prior =>
    let bs := prior.getD []
    let shared := s.kind == Lean.Lsp.SymbolKind.function && bs.head?.any (fun (x : Binding) =>
      x.symbol.kind == s.kind && x.scope == span)
    some (b :: if shared then bs.drop 1 else bs)
  {i with sites := .pure ⟨locals,computed,builtins⟩}

/-- A literal input belongs to this worker. A whole placeholder can
    supply a caller's name or carry a name from a fragment. -/
private def Index.inputOwner (i : Index) (b : Binding) : InputOwner :=
  let key := (i.doc.uri, b.scope.start.line+1, b.symbol.worker?.getD "")
  let owner := i.supplied.get[key]?
  let input := owner.bind fun info => info.binders.find? fun role => role.1 == b.symbol.target
  (input.map (·.2.2)).getD .lexical

/-- Only a nearer input from the same supplier can shadow a placeholder. -/
private def Index.placeholder? (i : Index) (p : Position) (name : String) : Option Symbol := do
  let here := fun b : Binding => b.symbol.kind == .variable && contains b.scope p
  let source ← (i.locals.getD name []).find? here
  let s := source.symbol
  if source.scope.start.line == p.line || (name.front != '`' && s.worker?.isNone) then return s
  for b in i.locals.getD s.target [] do
    unless b.symbol.worker?.isSome && here b do continue
    if b.scope.start ≤ source.scope.start then break
    if i.inputOwner b == i.inputOwner source then return {b.symbol with name}
  return s

/-- Resolve against the worker, but keep the spelling and range of
    each occurrence in the source that generated it. -/
private def Index.computedPlaces (i : Index) (d : Document) (terms : Array Token)
    (selected : Token → Option Callee) (finish : Position) (captures : Array (Token × Symbol))
    (fragment : Option InputSites) : Index := Id.run do
  let mut idx := i
  for (t,arg) in captures do
    let span := d.span (t,t)
    let some word := d.wordIn? span | continue
    let exact := idx.placeholder? span.start t.text
    if t.text.front == '`' && exact.isNone then continue
    let arg := exact.getD arg
    if exact.isNone && arg.placeType?.isNone then
      idx := idx.bind {arg with name := Source.memberName arg.name} arg.range
    idx := idx.authored d arg word span
  for t in terms do
    let p := d.start t
    if finish ≤ p then break
    let (name,start) := i.doc.nameAt t
    let span := ⟨start,d.stop t⟩
    let declared := (i.locals.getD name []).find? (fun b => b.symbol.range == span && b.symbol.kind == .variable)
    let checked := selected t
    let bound := checked.map (·.symbol) <|> declared.map (·.symbol)
    -- A selected receiver and a worker input can have the same public
    -- name but different record types. Use the written receiver here.
    let receiver? : Option Symbol := do
      guard (start < p && fragment.isSome)
      let root ← d.wordIn? span
      let s ← idx.localKind? .variable (d.start root) root.unquoted.text
      guard (s.placeType?.isSome || s.worker?.isSome)
      return s
    let here := receiver?.elim idx fun s => idx.bind {s with name := name.takeWhile (· != '.')} span
    -- Follow the selected group's fields or the captured record's type,
    -- even when an inner worker exposes the same path.
    let member := receiver?.bind fun receiver => do
      if receiver.placeType?.isNone then
        let visible := fun path =>
          ((i.locals.getD path []).find? fun b =>
            b.symbol.worker? == receiver.worker? && contains b.scope p).map (·.symbol)
        return ← i.dotted? visible name false
      guard ((i.localKind? .variable p name).any (·.worker?.isSome))
      here.dotted? (here.visible? p) name true
    let some (sym,hit) := (bound <|> member).map (·,span) <|> here.resolveToken? t p | continue
    let some word := d.wordIn? (d.span (t,t)) | continue
    -- A computed spelling can select the supplied worker name while a
    -- bare use of that spelling still reads the fragment's operand.
    let sym := if sym.kind == .variable && sym.worker?.isNone && word.unquoted.text != name &&
        fragment.any (fun info => info.fragment.get[name]?.any (·.location == sym.location)) then
      let b := (i.locals.getD name []).find? fun b => b.symbol.worker?.isSome && contains b.scope p
      b.elim sym (·.symbol)
    else sym
    let hit := if checked.any (·.receiver) then d.span (t,t) else hit
    let catalog := sym.kind matches .enumMember | .property | .constant
    let quoted := receiver?.any (·.name.front == '`')
    idx := idx.authored d sym word hit (if member.isSome || checked.isSome || catalog || quoted then "" else name)
  return idx

private structure FrameSource where
  start : Surface.Site
  stop : Surface.Site
  header : Nat × Spellings × Array Token × Bool
  tokens : Array Token
  rows : Thunk (Array (Array Token))
  selectors : Thunk (Array Token) := .mk fun _ => rows.get.flatten

private def Document.frameSource (doc : Document) (bounds : Range)
    (start := doc.map.site (Document.offset doc.map bounds.start))
    (stop := doc.map.site (Document.offset doc.map bounds.end)) : FrameSource :=
  let rows := doc.rows.extract (start.line-1) stop.line
  let tokens := rows.flatten.push (stop.token "<eof>")
  {start,stop,header := doc.headerSites start.line start.column,tokens,rows := rows.map Surface.Frame.rowTemplate}

/-- Token widths keep the authored coordinates when a worker substitutes
    names. Reuse the ordinary slot, call and grant readers on those names. -/
private def FrameSource.expand (src : FrameSource) (i : Index) (inputs : Option InputSites)
    (selected : Token → Option Callee) (literal : Bool) :
    Option Document × Array Token × Array (Token × Symbol) := Id.run do
  let d := i.doc
  let some info := inputs | return (none,#[],#[])
  let some env := info.caller? | return (none,#[],#[])
  let mut captures := #[]
  let codes := !i.codes.isEmpty
  let mut rows : Option (Array (Array Token)) := none
  let mut changed := #[]
  let selectors := if codes then src.selectors.get else #[]
  let mut offset := 0
  for terms in src.rows.get do
    let terms := if literal then workerTerms env terms else terms
    let mut row : Option (Array Token) := none
    let mut path := false
    for j in [:terms.size] do
      let t := terms[j]!
      if t.line == src.start.line && t.column < src.start.column then continue
      if t.line == src.stop.line && t.column ≥ src.stop.column then break
      if t.text == "." then continue
      let k := offset+j
      let member := (j > 0 && terms[j-1]!.text == ".") || (codes && k > 0 && selectors[k-1]!.text == "::")
      let bound := !literal && env.contains t.text
      let label := literal || terms[j+1]?.any (·.text == ":") && bound &&
        !Surface.Frame.localLabel terms j (Surface.Frame.Substitution.keyword env none terms)
      let u := expandPlace env t (member || label)
      path := t.text != u.text || (member && path)
      if path then row := some ((row.getD terms).set! j u)
      -- Keep a whole selection in its original spelling. Labels resolve
      -- against the called worker after substitution.
      if literal && (Surface.Frame.Family.inBraces t.text || (!member && t.text.front == '`')) &&
          !terms[j+1]?.any (·.text == ":") then
        if let some arg := info.fragment.get[Surface.Frame.Family.roleKey t.text]? then
          captures := captures.push (t,arg)
          continue
      -- A literal selector can resolve to a different field in each worker.
      if path || member || bound || (selected u).isSome ||
          (codes && ((Catalogs.memberOwner? selectors k).isSome || selectors[k+1]?.any (·.text == "::"))) then
        changed := changed.push u
    offset := offset + terms.size
    if let some edited := row then rows := some ((rows.getD d.rows).set! (terms[0]!.line-1) edited)
  return (rows.map (fun rows => {d with rows}),changed,captures)

/-- All lowered calls in this document can share the caller's import names. -/
def Index.methodAliases (i : Index) : Thunk Source.Symbols :=
  let names := i.calls.fileScope.elim {} (·.procedures)
  .mk fun _ => Source.preferredNames names

def Index.methodName (i : Index) (key : String) (aliases := i.methodAliases) :=
  if i.globals.contains key then key else (aliases.get[key]?).getD key

/-- Resolve one lowered member at its written position, including in a projected worker. -/
def Index.methodAt? (idx : Index) (number column : Nat) (target : String)
    (aliases : Thunk Source.Symbols) : Option (Position × Symbol) := do
  let tokens := idx.doc.row number
  let pos ← tokens.findIdx? (·.column == column)
  -- An indexed receiver locates its call at the member after the dot.
  let suffix := pos > 0 && tokens[pos-1]!.text == "."
  guard (suffix || tokens[pos+1]?.any (·.text == "."))
  let (name,next) ← (Surface.reference.finish {path := idx.doc.path,tokens,pos}).toOption
  guard (tokens[next.pos]?.any fun t => t.text == "(" || t.text == "<")
  let member ← tokens[next.pos-1]?
  let point := idx.doc.start member
  let spelling := if suffix then (idx.doc.nameAt member).1 else name.text
  guard ((idx.callee? point spelling).isNone)
  let key := idx.methodName target aliases
  let sym ← idx.callee? point key
  return (point,{sym with name := key})

/-- Lift a worker's emitted receiver calls onto tokens of the rendered page. -/
def Index.workerMethods (i : Index) (targets : Std.HashMap (Nat × Nat) String) : Std.HashMap Position Symbol := Id.run do
  let aliases := i.lowered.get.aliases
  let mut out := {}
  for (site,key) in targets do
    if let some (point,s) := i.methodAt? site.1 site.2 key aliases then out := out.insert point s
  return out

/-- Index the source spellings visible in this procedure. -/
private def Index.readFrame (index : Index) (p : Core.Proc) (bounds : Range) (source : FrameSource)
    (headers : Index) (owner : Symbol) (lifted : Bool) : Index × Range := Id.run do
  let inputs := index.supplied? owner
  let caller? := inputs.bind (·.caller?)
  -- A fragment supplies the initializer and the following calls,
  -- but the latter are outside the lifted procedure.
  let fragment := owner.lexical?.isSome
  let tail := fragment && !lifted
  let targets := if tail then none else headers.lowered.get.calls[(p.origin,p.sourceName)]?
  let selected : Token → Option Callee := match inputs, targets with
    | some info, some calls => fun t => do
      let target ← calls[(t.line,t.column)]?
      let name := t.unquoted.text
      let key ← [name,info.qualifier ++ name].find? fun key =>
        key == target || headers.calls.fileScope.any (fun f => f.procedures[key]? == some target)
      return {key,symbol := ← headers.globals[key]?}
    | _, _ => fun _ => none
  let (updated,changed,captures) := source.expand headers inputs selected fragment
  let doc := updated.getD headers.doc
  let source := updated.elim source fun d => d.frameSource bounds source.start source.stop
  let codes := if changed.isEmpty || index.codes.isEmpty then index.codes
    else {names := index.codes.names, tables := index.codes.tables, tokens := source.tokens}
  let index := {index with doc,codes,templates := .pure {}}
  let worker := {headers with doc}
  let methods := targets.elim {} worker.workerMethods
  let selected := if methods.isEmpty then selected else fun t =>
    (methods[doc.start t]?).map (fun s => {key := s.name, symbol := s, receiver := true}) <|> selected t
  let mut sites : Array Binding := #[]
  let mut members := #[]
  let mut parens : List (Thunk (Option CallLabels)) := []
  let mut lineLabels : Nat × Option CallLabels := (0,none)
  let start := source.start
  let stop := source.stop
  let mut finish := bounds.end
  let (body,header,annotations,core) := if tail then
    (Analysis.partitionPoint source.tokens (fun t => doc.start t < bounds.start),{},#[],true) else source.header
  let indent := if core then none else doc.frameIndent? start.line
  let mut names := header
  let mut types := annotations
  let mut typeStop := 0
  let mut skipThrough := 0
  -- Labels and their values can span lines inside a call.
  let tokens := source.tokens
  let inner := if tail then #[] else worker.scopedSlots p tokens body header inputs lifted (boundFields := fragment)
  let lexical := inner.filter (·.symbol.worker?.isSome)
  let nested := lifted || fragment || !lexical.isEmpty
  let scope := if lifted || fragment then {worker with sites := index.sites} else worker
  let scope := if lexical.isEmpty then scope else scope.withLocals (lexical.foldl Bindings.push scope.locals)
  let labelsAt := scope.labelScope? bounds selected (if tail then some owner else none)
  -- Recognize type arguments across count expressions. Keep the original tokens for links.
  let shape := if tokens.any (fun t => Surface.Frame.Logical.Rows.arrayHead t.text) then
    Surface.Frame.RowBinding.typeShape tokens (Surface.Frame.RowBinding.typedCounts tokens false) else tokens
  let mut markers := #[]
  for j in [1:(if index.calls.frames.isEmpty then 0 else body)] do
    if tokens[j-1]!.text == "%" then markers := markers.push j
  for j in [body:tokens.size-1] do
    let t := tokens[j]!
    if t.line ≤ skipThrough then continue
    if t.line == stop.line && t.column ≥ stop.column then break
    if j < typeStop then
      if startsName t.text then types := types.push (typeToken tokens j t)
      if t.text == "@" then typeStop := 0
      continue
    if parens.isEmpty && t.line > start.line then
      let closed := match indent with
        | some col => t.column ≤ col && t.line != tokens[j-1]!.line
        | none => t.text == "end" && (doc.row t.line).size == 1
      if closed then
        finish := doc.start t
        break
    -- A worker's declarations and calls belong to its lifted body.
    if nested && t.line > start.line && t.line != tokens[j-1]!.line then
      if let some (_,last) := index.lowered.get.workerHeaders.get[t.line]? then
        skipThrough := last
        continue
    if t.text == "let" || (t.text == "locals" && indent.isNone) then
      let (row,last) := Surface.Authoring.continuedRow doc.rows (t.line-1)
      let op := Surface.Frame.Logical.Calls.inlineStart row 0 row.size
      if row[op]?.any (·.column == t.column) && row[op+1]?.any (fun n => startsName n.text) then
        let (places,refs) := declarations row (op+1) row.size names types
        names := places
        types := refs
        skipThrough := last
        continue
    if let some (arg,last) := Surface.Frame.RowBinding.layoutOperand? tokens j then
      if index.syntaxSites.get.contains (doc.start t) then
        for k in [arg:last] do
          if startsName tokens[k]!.text then types := types.push (typeToken tokens k tokens[k]!)
    if t.text == "then" then lineLabels := (0,none)
    let typed := tokens[j+1]?.any (·.text == ":")
    if t.text == "<" && j > 0 then
      typeStop := (Surface.Parser.applicationEnd shape j tokens[j-1]! t).getD 0
    else if t.text == "(" then parens := (Thunk.mk fun _ => labelsAt t) :: parens
    else if t.text == ")" then parens := parens.drop 1
    else if t.text == "%" && (tokens[j-1]!.text matches "(" | ",") then
      markers := markers.push (j+1)
    else if t.text == "." && j > 0 && j + 1 < tokens.size then
      members := members.push (tokens[j-1]!,tokens[j+1]!)
    else if typed then
      if parens.isEmpty && lineLabels.1 != t.line then lineLabels := (t.line,labelsAt t)
      if let some labels := parens.head?.elim lineLabels.2 (·.get) then
        let stop := doc.stop t
        let (name,start) := if j > 0 && tokens[j-1]!.text == "." then doc.nameAt t else (t.unquoted.text,doc.start t)
        if let some formal := labels.fields.get name then
          let label := index.formalLabel labels.symbol name formal
          sites := sites.push ⟨label,⟨start,stop⟩⟩
          if let some actual := tokens[j+2]? then
            if !formal.live && p.locals.any (·.name == actual.unquoted.text) then
              names := remember names actual true
          continue
      typeStop := (Surface.Frame.Logical.typedInitializer? tokens j).getD 0
    names := remember names t (typed || tokens[j+1]?.any (·.text == ":="))
  let bounds : Range := ⟨bounds.start,finish⟩
  if tail then
    let idx := index.withLocals (sites.foldl Bindings.push index.locals)
    return (idx.computedPlaces headers.doc changed selected finish captures inputs,bounds)
  let logical := if lifted then none else inputs.bind (·.logical)
  let labels := Surface.Frame.inputLabels (logical <|> (index.calls.find? p.sourceName).bind (·.frame.logical))
  let typeNames := index.typeNames
  let first := fun key => names[key]?.map Prod.fst
  let mut supplied := if lifted then none else inputs.map (·.places)
  let mut grants : Std.HashSet String := {}
  for j in markers do
    let (label,extra) := Surface.Frame.Logical.signatureAt tokens j
    let marker := "%" ++ label.text
    let some (frame,state) := index.calls.frame? marker | continue
    let last := j + (if state.isSome then extra - 2 else extra)
    let loc := doc.atSpan (tokens[j]!,tokens[last]!)
    let owner := index.typeNames.getD frame.key frame.key
    if let some sym := index.hiddenTypes[owner]? <|> index.globals[owner]? then
      let name := state.elim label.text fun s => label.text.dropRight (s.length+1)
      let scope := ⟨loc.range.start,doc.stop tokens[j+extra]!⟩
      sites := sites.push ⟨{sym with name},scope⟩
      if j < last then
        if let some alias := index.localKind? .module loc.range.start tokens[j]!.unquoted.text then
          sites := sites.push ⟨alias,scope⟩
    -- Only the first header occurrence introduces the grant's places.
    if j ≥ body || grants.contains frame.key then continue
    grants := grants.insert frame.key
    let places := index.calls.framePlaces doc.path marker
    supplied := some (places.foldl (fun m s => m.insertIfNew s.name loc) (supplied.getD {}))
  let mut locals := doc.parameters index.locals p.params bounds types first
  for s in Core.ExclusiveSlices.namedChildren p ++ (if lifted then p.locals else p.slots) do
    let name := Surface.Frame.inputLabel labels (SourceSlots.operandLabel s.name)
    -- A splice declares each of its places at the qualifier.
    let key := if name == s.name then name else name.takeWhile (· != '.')
    let loc := supplied.bind (·[key]?)
    let named : Option Location := do
      if let some site := loc then return site
      -- Several lowered locals can share a source line. Prefer the
      -- written place to a type or other use on that line.
      if let some t := first key then return doc.atToken t
      guard (startsName key)
      let (_,line) ← s.location.bind Core.sourceLine?
      let t ← doc.findName key line 1
      guard (contains bounds (doc.start t))
      return doc.atToken t
    let some site := named | continue
    let scope := loc.elim bounds fun site => {bounds with start := site.range.end}
    locals := locals.push ⟨typedPlace typeNames name site s.ty,scope⟩
  for (label,_) in p.labels do
    let some t := first label | continue
    let labels := doc.rows.extract bounds.start.line (bounds.end.line+1)
    let decl := labels.findSome? fun row => do
      let head ← row[0]?
      guard (head.text == label && (row[1]?).any (·.text == ":"))
      return head
    locals := locals.push ⟨doc.symbol (decl.getD t) .constant (label ++ ":"),bounds⟩
  let idx := (index.withLocals (inner.foldl Bindings.push locals)).qualifiers p header members (!labels.isEmpty)
  let idx := idx.withLocals (sites.foldl Bindings.push idx.locals)
  -- A substituted selector can differ from the name bound in the source.
  let idx := if methods.isEmpty then idx else {idx with lowered := .pure {idx.lowered.get with methods}}
  let idx := (idx.annotate types idx.locals (idx.familyAt bounds.start)).computedPlaces
    headers.doc changed selected finish captures (if fragment then inputs else none)
  if !lifted && (owner.name.contains '{' || caller?.any (·.contains owner.name)) then
    if let some word := headers.doc.wordIn? owner.range then
      return (idx.authored headers.doc owner word owner.range,bounds)
  return (idx,bounds)

/-- Only the bindings and matched occurrences come back from the
    projected document. Keep the caller's source and global headers. -/
def Index.frameSlots (i : Index) (p : Core.Proc) (bounds : Range) (source : FrameSource) (headers : Index)
    (owner : Symbol) (lifted := false) :=
  let read := i.readFrame p bounds source headers owner lifted
  let result := read.1
  ({i with sites := result.sites},read.2)

private def nominalHead (row : Array Token) (start := 0) :=
  -- The longest declaration head is `pub opaque mobile record Name`.
  let head := row.extract start (start+5)
  let (_,_,words) := Source.recordModifiers (Source.nominalHeader (head.toList.map (·.text))).2
  start + (head.size - words.length)

private def nominalKind (kind : String) :=
  (kind matches "frame" | "packed" | "codes") || Surface.Frame.TypeNames.dataKinds.contains kind

private abbrev Instances := Std.HashMap (String × Nat × String) Surface.Frame.Substitution.Bindings

@[inline] private def generatedName? (row : Array Token) (env : Surface.Frame.Substitution.Bindings)
    (first : Nat) (accept : String → Bool) : Option String := do
  guard (first < row.size)
  let word := Surface.Frame.Substitution.keyword env none row
  let (j,kind) := word first
  guard (j < row.size && accept kind)
  return Source.memberName (word j).2

/-- A family instance can have no parameters. -/
private def generated (site : Surface.Frame.RowOrigin) :=
  !site.caller.isEmpty || site.instance?.isSome

/-- Index the substitutions by source row and expanded declaration name. -/
private def instances (docs : Std.HashMap String Document) (file : String)
    (expansion : Option Surface.Frame.Expansion) : Instances := Id.run do
  let some e := expansion | return {}
  let mut fields := {}
  for site in e.sites do
    if site.caller.isEmpty then continue
    let some doc := docs[site.file.getD file]? | continue
    let row := doc.row site.number
    let some name := generatedName? row site.caller (nominalHead row) (fun k => nominalKind k || k == "table") | continue
    fields := fields.insert (doc.uri,site.number,name) site.caller
  return fields

private def fieldSites (doc : Document) (site : Token × String) (names : Thunk Instances) := Id.run do
  let head := doc.row site.1.line
  let first := Analysis.partitionPoint head (·.column < site.1.endColumn)
  let mut ts := head.extract first head.size
  for row in doc.rows[site.1.line:] do
    if row[0]?.any (·.column ≤ head[0]!.column) then break
    ts := ts ++ row
  let some env := names.get[(doc.uri,site.1.line,site.2)]? | return (ts,declarations ts 0 ts.size)
  let terms := Surface.Frame.rowTemplate ts
  return (terms,declarations terms 0 terms.size (expand := expandPlace env))

/-- The same family and name can denote different declarations in other modules. -/
private def instanceName (doc : Document) (issuer name : String) :=
  if doc.uri == issuer then name else issuer ++ "#" ++ name

/-- Two layouts can share a field spelling and its entire source range. -/
private def fieldSymbol (doc : Document) (owner key : String) (t : Token) (detail : String) : Symbol :=
  {doc.symbolAt key (t,t) .field detail with target := owner}

private def packedDetail (key : String) (f : Core.PackedField) : String :=
  let layout := Surface.Frame.PackedLayout.ofFormat f.format
  let (access,offset) := match f.offset with
    | some byte => (key,toString byte)
    | none => (key ++ "[i]",s!"{layout.bytes} * i")
  s!"{access} → {layout.valueType} ({f.format.spelling} at byte {offset})"

private def layoutSelector? (calls : Surface.Frame.Callables) (alias key : String) (s : Symbol) : Option Symbol := do
  guard (!alias.contains '.' && (calls.typeScope.alias? key).any (·.1.isEmpty))
  let fmt ← (← calls.storageType? key).packedFormat?
  let s := s.withPlace (.packedBytes false fmt)
  if fmt matches .packet .. then return s
  let detail := packedDetail alias ⟨fmt,none⟩
  return {s with kind := .field,presentation := .pure {detail}}

private def packetSymbols (doc : Document) (site : Token × String) (entries : Core.PackedFields)
    (tokens : Spellings) (owner : String) : Symbols := Id.run do
  let mut fields := {}
  for (key,f) in entries do
    let some (t,_) := tokens[key]? | continue
    let detail := packedDetail (site.2 ++ "." ++ key) f
    let s := fieldSymbol doc owner key t detail
    fields := fields.insert key (if f.offset.isNone then s.withPlace (.packedBytes false f.format) else s)
  return fields

/-- An indexed edit can delegate to a shared private worker. Its header
    and action both name the original call site. -/
def editAction? (d : Source.Declaration) : Option (String × Source.Line) := do
  guard (d.body.size == 2)
  let p ← d.procedure
  let action := d.body[0]!
  guard (action.number == d.header.number && action.column == d.header.column &&
    action.file == d.header.file && d.header.words.head? == some "private" && d.body[1]!.words == ["return","ok"])
  return (Source.Targets.name p.name,action)

def callTarget? (line : Source.Line) (editors : Thunk Source.Symbols) : Option String := do
  let [key] := Source.Targets.ofInstruction line.content | none
  if line.content matches .text ("edit.call" :: _) then return editors.get.getD key key
  return key

/-- Nested edits emit their innermost action first. Reuse its selected
    target wherever the caller enters the same worker. -/
def editTargets (unit : Source.Module) : Source.Symbols :=
  unit.declarations.foldl (fun names d => Id.run do
    let some (worker,action) := editAction? d | return names
    let some key := callTarget? action (.pure names) | return names
    return names.insert worker key) {}

/-- Expressions point at the callee. Instructions point at the verb. -/
private def Document.callColumn (doc : Document) (line : Source.Line) : Nat :=
  let row := doc.row line.number
  let j := Analysis.partitionPoint row (·.column < line.column)
  if j+1 ≥ row.size then line.column else
    let k := if row[j]!.text == "call" then j+1 else Surface.Frame.Logical.Calls.callee row j row.size
    if k > j && row[k]?.any (fun t => nameToken t || t.text == "{") then row[k]!.column else line.column

/-- A fragment can emit a worker into a procedure in another file.
    Match the caller’s lexical frame to the authored lifted declaration. -/
def fragmentPlaces (units : List Source.Module) (file : String) (visible : String → String) :
    ScopedPlaces := Id.run do
  let mut out := {}
  for u in units do
    let authored := memoize fun _ => Analysis.Associations.indexBy
      (fun d : Source.Declaration => d.procedure.map fun p => visible (d.sourceName?.getD (Source.Targets.name p.name)))
      id u.declarations.toList
    for d in u.declarations do
      let some xs := d.scopedPlaces? | continue
      let some p := d.procedure | continue
      let keep := xs.filter fun x => x.call?.isSome && Identifier.privateName x.name &&
        (authored.get[some x.slot]?).any (·.header.file == some file)
      unless keep.isEmpty do
        out := out.insert (u.file.getD file,visible (d.sourceName?.getD (Source.Targets.name p.name))) keep
  return out

/-- Index the keyword column and last initializer row of each local worker. -/
def workerKeywords (places fragments : ScopedPlaces) : Std.HashMap Nat (Nat × Nat) := Id.run do
  let mut workers := {}
  for (issued,entries) in [(false,places),(true,fragments)] do
    for (_,xs) in entries do
      for x in xs do
        if let some ((line,column),_) := x.call? then
          if issued || !Identifier.privateName x.name then workers := workers.insert line (column,x.start.1)
  return workers

/-- Use one traversal of the file's lowered bodies for receiver methods,
    lexical places and the calls selected separately by each worker. -/
def Index.bodyUses (idx : Index) (units : List Source.Module) (origin : String)
    (namespaces : Bool) (visible : String → String := id) : Index :=
  let lowered : Thunk BodySites := .mk fun _ => Id.run do
    let aliases := idx.methodAliases
    let mut sites := idx.lowered.get
    for unit in units do
      let editors : Thunk Source.Symbols := .mk fun _ => editTargets unit
      for d in unit.declarations do
        unless d.procedure.isSome && d.header.file == some origin do continue
        let generated := idx.templates.get.contains d.header.number
        let name := (unit.file.getD origin,visible (d.sourceName?.getD (Source.Targets.name d.procedure.get!.name)))
        let places := d.scopedPlaces?.elim sites.places (sites.places.insert name)
        sites := {sites with places}
        for line in d.body do
          if let some target := callTarget? line editors then
            if generated then
              if namespaces || (idx.doc.row line.number).any (·.text == ".") then
                let calls := sites.calls.alter name fun prior =>
                  some ((prior.getD {}).insert (line.number,idx.doc.callColumn line) target)
                sites := {sites with calls}
            else if let some (point,sym) := idx.methodAt? line.number line.column target aliases then
              sites := {sites with methods := sites.methods.insert point sym}
    let places := sites.places
    let fragments := Thunk.mk fun _ => fragmentPlaces units origin visible
    return {sites with aliases, fragments, workerHeaders := .mk fun _ => workerKeywords places fragments.get}
  {idx with lowered}

/-- A package may already have this definition under its declared name.
    Present its types in the caller's scope without changing the link. -/
private def displayType (symbols : Symbols) (name : String) (s : Symbol) : Symbols :=
  match symbols[name]? with
  | none => symbols.insert name s
  | some old =>
    if old.kind == .struct && (old.location.isNone || old.location == s.location) then symbols.insert name s else symbols

private def Index.presentType (idx : Index) (name : String) (s : Symbol) :=
  let clash := idx.globals[name]?.any (·.kind == .function)
  let idx := if !s.location.any (·.uri == idx.doc.uri) then idx
    else if s.name != s.target then
      (idx.doc.wordIn? s.range).elim idx fun word => idx.authored idx.doc s word s.range
    else if clash then idx.bind s s.range else idx
  {idx with
    globals := displayType idx.globals name s
    hiddenTypes := if clash then idx.hiddenTypes.insert name s else idx.hiddenTypes}

private def Index.declaredFields (i : Index) (doc : Document) (name : String) (members : Symbols)
    (generated : Bool) : Index := Id.run do
  let mut idx := {i with fields := i.fields.insert name members}
  if doc.path != i.doc.path then return idx
  for (key,field) in members do
    if generated then
      if let some word := doc.wordIn? field.range then
        if word.unquoted.text != key then
          idx := idx.authored doc field word field.range
          continue
    if (i.visible? field.range.start key).isSome then idx := idx.bind field field.range
  return idx

private def Document.declarationHead? (doc : Document) (site : Source.Line) : Option (Array Token × Nat × Token) := do
  let row := doc.row site.number
  let start ← row.findIdx? (·.column ≥ site.column)
  let first := nominalHead row start
  guard (first < row.size)
  return (row,Surface.Frame.Template.entry row first)

/-- Keep the authored spelling and the identity of its expansion. -/
def Document.typeSite? (doc : Document) (d : Source.Declaration) (visible : String) : Option (Token × String) := do
  let key := Identifier.short (d.sourceName?.getD visible)
  let (row,j,_) ← doc.declarationHead? d.header
  if let some t := row[j]? then
    if t.unquoted.text == key then return (t,key)
    let (stop,word) := Surface.Frame.Template.entry row j
    let (_,_,form) := Source.recordModifiers d.header.words
    if stop > j+1 || form.head?.any nominalKind then
      return (word,key)
  return (← doc.findName key d.header.number d.header.column,key)

def Document.nominalSymbol (doc : Document) (site : Token × String) (d : Thunk Source.Declaration) : Symbol :=
  {name := site.1.unquoted.text, target := site.2, kind := .struct, location := some (doc.atToken site.1),
   presentation := Thunk.mk fun _ => {detail := String.intercalate " " d.get.nominalWords}}

/-- Field visibility belongs to the checked record. The provider supplies
    source locations only when it ships the declaration. -/
private def Index.recordFields (idx : Index) (r : Core.Record) (origin : String)
    (symbol : String → String → Option Symbol) : Symbols := Id.run do
  let mut fields := {}
  for f in r.fields do
    unless r.canReadFieldAt ⟨origin,some origin⟩ f.name do continue
    let detail := f.name ++ ": " ++ Surface.Frame.TypeNames.resolve idx.typeNames f.ty.spelling
    let some s := symbol f.name detail | continue
    fields := fields.insert f.name (s.withPlace f.ty)
  return fields

def Index.archiveTypes (idx : Index) (types : List Core.Record) (origin : String) : Index :=
  let symbol := fun name detail => some {name,kind := .field,presentation := .pure {detail} : Symbol}
  let fields := types.foldl (init := idx.fields) fun tab r =>
    tab.insertIfNew r.name (idx.recordFields r origin symbol)
  {idx with fields,properties := ⟨types ++ idx.properties.records,origin⟩}

private def Index.grantView (i : Index) (name key : String) (s : Symbol) (pub : Bool) : Symbol :=
  let calls := i.calls
  let origin := i.doc.path
  let types := i.typeNames
  {s with typeName := key,presentation := Thunk.mk fun _ =>
    let places := calls.framePlaces origin ("%" ++ name)
    let fields := places.map fun f => f.name ++ ":" ++ Surface.Frame.TypeNames.resolve types (f.type.getD "vacant")
    {detail := String.intercalate " " ((if pub then "pub frame" else "frame") :: name :: fields)}}

private def grantStates (names : List String) : Symbols :=
  Std.HashMap.ofList <| ("empty" :: names).map fun name =>
    (name,{name,kind := .field,presentation := .pure {detail := "state " ++ name}})

/-- A type annotation or initializer can spell the following label. -/
private def nextLabel (row : Array Token) (env : Option Surface.Frame.Substitution.Bindings)
    (name : String) (j : Nat) :=
  Surface.Frame.Logical.Calls.through row.size (fun p =>
    let t := row[p]!
    (env.elim t (fun caller => expandPlace caller t false)).unquoted.text != name ||
      (p > j && row[p-1]!.text matches ":" | "=" | ".")) j

/-- Locate the fields in the checked schema. Keep the concrete field name
    and the authored range when a family generates several declarations. -/
private def Document.schemaFields (doc : Document) (line : Nat) (owner : Symbol)
    (columns : Array (String × String))
    (env : Option Surface.Frame.Substitution.Bindings) : Std.HashMap String Symbol := Id.run do
  let row := doc.row line
  let row := if env.isSome then Surface.Frame.rowTemplate row else row
  let first := if owner.range.start.line+1 == line then
    Analysis.partitionPoint row (fun t => doc.start t < owner.range.end) else 0
  let mut j := first+1
  let mut sites := {}
  for (key,ty) in columns do
    let k := nextLabel row env key j
    let some site := row[k]? | continue
    j := k+1
    let head := key ++ ": " ++ ty
    let sym := {doc.symbol site .property head with name := key, target := owner.target ++ "." ++ key}
    sites := sites.insert key sym
  return sites

private def fieldType (col : Surface.Frame.CodeColumns.Column) : String :=
  match col.encoding with
  | .unsigned w => s!"u{w.bits}"
  | .floating p => p.spelling
  | .bytes => "bytes"

private def Document.catalog (doc : Document) (family : Symbol) (name : String)
    (labels : Thunk (Std.HashMap String Token)) (columns : Thunk (Std.HashMap String Symbol)) : Catalog :=
  let member := fun key word =>
    {doc.symbol word .enumMember (name ++ "::" ++ key) with name := key, target := family.target ++ "::" ++ key}
  ⟨family,labels,member,columns⟩

/-- Numeric tables are linked as individual column workers. Rejoin those
    that share an authored table header and retain their schema order. -/
private structure TableHead where
  doc : Document
  family : Symbol
  line : Nat
  columns : List (String × String)
  env : Thunk (Option Surface.Frame.Substitution.Bindings)

private def TableHead.catalog (h : TableHead) : Catalog :=
  let fields := Core.deferredIndex fun _ =>
    h.doc.schemaFields h.line h.family h.columns.reverse.toArray h.env.get
  h.doc.catalog h.family h.family.name (.pure {}) fields

private def Document.addTable (doc : Document) (d : Source.Declaration) (id issuer : String)
    (substs : Thunk Instances) (heads : Std.HashMap String TableHead) : Std.HashMap String TableHead := Id.run do
  let (owner,cols) := match d.tableType? with
    | some (.column ty) | some (.codeColumn ty) =>
      let (key,field) := (Identifier.qualified id).getD (id,id)
      (key,[(field,ty)])
    | _ => (id,[])
  if let some h := heads[owner]? then
    return heads.insert owner {h with columns := cols ++ h.columns}
  let raw := d.sourceName?.getD id
  let name := Identifier.short (if cols.isEmpty then raw else (Identifier.qualified raw).elim raw Prod.fst)
  let some (row,j,kind) := doc.declarationHead? d.header | return heads
  let env := Core.deferredIndex fun _ => substs.get[(doc.uri,kind.line,name)]?
  unless j < row.size && (kind.text == "table" || env.get.any fun e => (expandPlace e kind false).text == "table") do
    return heads
  let t := (Surface.Frame.Template.entry row j).2
  let family := {doc.symbol t .constant ("table " ++ name) with target := instanceName doc issuer name}
  let line := if cols.isEmpty then t.line else
    1 + Surface.Frame.Logical.Calls.through doc.rows.size (fun p => doc.rows[p]!.isEmpty) t.line
  return heads.insert owner ⟨doc,family,line,cols,env⟩

private def Document.codeMembers (doc : Document) (d : Source.Declaration)
    (env : Option Surface.Frame.Substitution.Bindings) : Std.HashMap String Token := Id.run do
  let schema := (Surface.Frame.CodeColumns.schema? d).isSome
  let mut symbols := {}
  for i in [schema.toNat:d.body.size] do
    let line := d.body[i]!
    let row := doc.row line.number
    let row := if env.isSome then Surface.Frame.rowTemplate row else row
    let mut j := if line.number == d.header.number then ((row.findIdx? (·.text == "=")).getD row.size)+1 else 0
    for label in (if schema then line.words.take 1 else line.words) do
      let member := label.takeWhile (· != '=')
      let k := nextLabel row env member j
      let some site := row[k]? | continue
      j := k+1
      symbols := symbols.insert member site
  return symbols

def Index.frameTypes (index : Index) (docs : Std.HashMap String Document)
    (units : List Source.Module) (types : List Core.Record) (origin : String) (keys : Source.FileNames)
    (expansion : String → Option Surface.Frame.Expansion) : Index := Id.run do
  let mut idx : Index := {index with properties := ⟨types ++ index.properties.records,origin⟩}
  let records := Core.Record.byName types
  let names := index.typeNames
  let mut annotations := #[]
  let mut catalogs : Std.HashMap String Catalog := {}
  let mut data := {}
  let mut rows := index.codes.rows
  for unit in units do
    let file := unit.file.getD ""
    let issuer := docs[file]?.elim file (·.uri)
    let substitutions := Core.deferredIndex fun _ => instances docs file (expansion file)
    for d in unit.declarations do
      let (_,_,words) := Source.recordModifiers d.header.words
      let kind :: n :: _ := words | continue
      if kind == "table" && !keys.tables.isEmpty then
        if let some doc := docs[d.header.file.getD ""]? then
          data := doc.addTable d n issuer substitutions data
        continue
      unless nominalKind kind && (kind != "codes" || !keys.codes.isEmpty) do continue
      let some doc := docs[d.header.file.getD ""]? | continue
      let name := Source.Targets.name n
      let visible := if kind == "codes" then n else names.getD name name
      let some site := doc.typeSite? d visible | continue
      let owner := instanceName doc issuer site.2
      let t := site.1
      if kind == "codes" then
        let family := {doc.symbol t .enum ("codes " ++ site.2) with target := owner}
        let labels := Core.deferredIndex fun _ => doc.codeMembers d (substitutions.get[(doc.uri,t.line,site.2)]?)
        let columns := Core.deferredIndex fun _ =>
          let fields := (Surface.Frame.CodeColumns.columns d id).toOption.getD #[]
          if fields.isEmpty then {} else
          doc.schemaFields d.body[0]!.number family (fields.map fun col => (col.field,fieldType col))
            (substitutions.get[(doc.uri,t.line,site.2)]?)
        let group := doc.catalog family site.2 labels columns
        catalogs := catalogs.insert n group
        if doc.uri == idx.doc.uri then
          rows := rows.insertIfNew (d.body.back?.elim t.line (·.number)) group
        continue
      let inScope := idx.calls.nominals.getD visible visible == name
      let env : Thunk _ := .mk fun _ =>
        if doc.uri == issuer then substitutions.get[(doc.uri,t.line,site.2)]? else none
      let symbol := {doc.nominalSymbol site (Surface.Frame.TypeNames.declaration names d) with target := owner}
      if kind == "frame" then
        let s := idx.grantView visible name symbol d.exported
        if inScope then idx := idx.presentType visible s
        let some frame := idx.calls.frames[name]? | continue
        if doc.uri == idx.doc.uri then
          if s.name != visible then idx := idx.bind s s.range
          let (ts,tokens,refs) := fieldSites doc site substitutions
          let scope := ⟨doc.stop t,doc.stop (ts.back?.getD t)⟩
          for f in frame.fields do
            let some (word,_) := tokens[f.name]? | continue
            let detail := f.name ++ ": " ++ Surface.Frame.TypeNames.resolve names (f.type.getD "vacant")
            idx := idx.bind (fieldSymbol doc owner f.name word detail) scope
          if let some caller := env.get then
            for t in ts do
              unless t.text.contains '{' do continue
              let key := Surface.Frame.Substitution.text t.text caller
              let some f := idx.localKind? .field (doc.start t) key | continue
              let span := doc.span (t,t)
              if let some word := doc.wordIn? span then idx := idx.authored doc f word span
          annotations := annotations ++ refs
        let mut states := grantStates []
        for line in d.body do
          let "state" :: key :: _ := line.words | continue
          let row := Surface.Frame.rowTemplate (doc.row line.number)
          let first := Analysis.partitionPoint row (·.column < line.column)
          let some word := row[first+1]? | continue
          let detail := if doc.uri == idx.doc.uri then String.intercalate " " line.words else "state " ++ key
          states := states.insert key (fieldSymbol doc owner key word detail)
        idx := idx.declaredFields doc name states env.get.isSome
        continue
      if kind == "bytefields" || (words matches "type" :: _ :: "packed" :: _) then
        let (_,tokens,refs) := fieldSites doc site substitutions
        if doc.uri == idx.doc.uri then
          for ref in refs do annotations := annotations.push {ref with role := .intrinsic}
        let layout : Option (String × Core.PackedFields) := do
          if let "type" :: _ :: "packed" :: cells := words then
            let (id,fields) ← (Core.packedDeclaration n cells).toOption
            return (id.val,fields)
          -- Admission already checked names and disjointness across entries.
          let extent ← (Core.ByteFields.literal (← words[2]?)).toOption
          let mut fields : Core.PackedFields := {}
          for entry in words.drop 3 do
            let [f] ← (Core.ByteFields.addField n extent [] entry).toOption | none
            fields := fields.insert f.name ⟨.integer f.layout,some f.offset.toNat⟩
          return (name,fields)
        let some (key,entries) := layout | continue
        if inScope then idx := idx.presentType visible {symbol with typeName := key}
        idx := idx.declaredFields doc key (packetSymbols doc site entries tokens owner) env.get.isSome
        continue
      if inScope then idx := idx.presentType visible symbol
      if kind == "type" && doc.uri == idx.doc.uri then
        let (row,_) := Surface.Authoring.continuedRow doc.rows (t.line-1)
        let params := (idx.calls.typeScope.alias? name).elim [] Prod.fst
        idx := idx.withLocals (doc.parameters idx.locals params ⟨doc.stop t,doc.stop row.back!⟩ row)
        if let some eq := row.findIdx? (·.text == "=") then
          for j in [eq+1:row.size] do annotations := annotations.push (typeToken row j row[j]!)
      let some r := records[name]? | continue
      let (ts,tokens,refs) := fieldSites doc site substitutions
      if doc.uri == idx.doc.uri then
        idx := idx.withLocals (doc.parameters idx.locals r.params ⟨doc.stop t,doc.stop (ts.back?.getD t)⟩ ts)
        annotations := annotations ++ refs
      let fields := idx.recordFields r origin fun key detail =>
        (tokens[key]?).map fun (t,_) => fieldSymbol doc owner key t detail
      idx := idx.declaredFields doc name fields env.get.isSome
  -- Display one spelling in signatures while indexing every visible import.
  let mut globals := idx.globals
  let mut layouts := idx.fields.getD "bytes" {}
  let mut members := idx.fields
  for (alias,key) in idx.calls.nominals.bindings do
    let preferred := idx.typeNames.getD key key
    let some s := idx.hiddenTypes[preferred]? <|> idx.globals[preferred]? | continue
    if s.location.isNone then
      if let some frame := idx.calls.frames[key]? then
        globals := globals.insert alias (idx.grantView preferred key s true)
        members := members.insertIfNew key (grantStates (frame.states.map Prod.fst))
        continue
    if preferred != alias then globals := displayType globals alias s
    if let some field := layoutSelector? idx.calls alias key s then layouts := layouts.insert alias field
  let fields := if layouts.isEmpty then members else members.insert "bytes" layouts
  let templateRows (rows : Thunk (Std.HashMap Nat Surface.Frame.Substitution.Bindings)) (file : String) :=
    match expansion file with
    | none => rows
    | some e => Thunk.mk fun _ => e.sites.foldl (init := rows.get) fun acc site =>
        if !generated site || site.file.getD file != origin then acc else acc.insertIfNew site.number site.caller
  -- The first body supplies the default rendering and the active call label.
  let own := templateRows index.templates origin
  let templates := if index.issued.isEmpty then own else units.foldl (init := own) fun rows u =>
    let file := u.file.getD origin
    if index.issued.contains file then templateRows rows file else rows
  -- Join catalogs by their physical IDs, independently of any type
  -- or slot using the same name.
  let codes : Catalogs := if catalogs.isEmpty && data.isEmpty then index.codes else Id.run do
    let bind := fun (keys : Source.Symbols) (groups old : Std.HashMap String Catalog) =>
      if groups.isEmpty then old else keys.fold (fun m key id => groups[id]?.elim m (m.insert key)) old
    let sources := data.map fun _ head => head.catalog
    let mut sites := rows
    for (id,head) in data do
      if head.doc.uri == index.doc.uri then
        if let some group := sources[id]? then sites := sites.insertIfNew head.line group
    return {
      rows := sites, tables := bind keys.tables sources index.codes.tables
      names := bind keys.codes catalogs index.codes.names
      tokens := if index.codes.tokens.isEmpty then (index.doc.rows.map Surface.Frame.rowTemplate).flatten else index.codes.tokens}
  let typed := {index with
    globals, fields, codes, templates, properties := idx.properties, hiddenTypes := idx.hiddenTypes, sites := idx.sites}
  return typed.annotate annotations index.locals

private def workerHeader (row : Array Token) : Array Token := Id.run do
  let first := if row[0]?.any (·.text == "pub") then 1 else 0
  if row[first]?.any (fun t => t.text matches "asm" | "ambient") then
    return row.extract (first+1) row.size
  if row[first]?.any (·.text == "extern") then
    let words := Surface.Frame.rowTemplate (row.extract first row.size)
    if let some i := Surface.Frame.Logical.providerHead? words then return words.extract i words.size
  return row

/-- Read an authored header before namespace and static expansion. -/
def Document.frameName (doc : Document) (target : String) (call : Surface.Frame.Callable) : String := Id.run do
  let row := workerHeader (doc.row call.origin.number)
  let i := Surface.Frame.Logical.nameIndex row
  if row[i-1]?.any (fun t => t.text == "fn" || t.text == "proc") && row[i]?.any (·.column ≥ call.origin.column) then
    let (stop,t) := Surface.Frame.Template.entry row i
    -- An unnamed `fn` in the initializer of `extern` has no header name.
    if (startsName t.text || t.text.front == '{') && !row[stop]?.any (·.text == ".") then return t.text
  return (call.frame.member.map (·.name)).getD target

def Index.headers (idx : Index) (docs : Std.HashMap String Document) (declared : String → String)
    (members : List (String × Surface.Frame.Callable)) : Index := Id.run do
  let calls := idx.calls
  let types := idx.typeNames
  let path := idx.doc.path
  let mut globals := idx.globals
  for (target,c) in members do
    let some doc := docs[c.origin.file.getD "<source>"]? | continue
    -- Keep imported spellings for lookup and the provider's member for
    -- reference identity. Generated members can share an authored name.
    let key := if doc.path == path then target else declared target
    let name := doc.frameName key c
    let loc := c.origin
    let point := (Surface.Site.atPosition loc.number loc.column).token ""
    let ts := (doc.findProcedure name loc.number loc.column).getD (point,point)
    globals := globals.insert target (doc.frameSymbol name ts key (Surface.Driver.frameSignatureInfo calls target c types))
  return {idx with globals}

/-- Use the exact prefix bound to each header. Several generated workers
    can share a single authored declaration. -/
def Document.headerNamespaces (doc : Document) (file : String) (headers : Source.Bodies.Headers)
    (expansion : Option Surface.Frame.Expansion) : Array (Nat × String) := Id.run do
  let some e := expansion | return #[]
  if headers.fold (fun empty _ h => empty && h.qualifier.isEmpty) true then return #[]
  let mut names : Std.HashMap Nat (List String) := {}
  for (n,h) in headers do
    let some site := e.site? n | continue
    unless site.file.any (· != file) do
      names := names.alter site.number fun prior => some (h.qualifier :: prior.getD [])
  let mut changes := #[]
  let mut active := ""
  let mut stop := 0
  for j in [:doc.rows.size] do
    if j < stop then continue
    let top := doc.rows[j]![0]?.any (·.column == 1)
    for q in names.getD (j+1) (if top then [""] else []) do
      if q != active then
        changes := changes.push (j+1,q)
        active := q
    unless active.isEmpty do stop := (Surface.Authoring.continuedRow doc.rows j).2
  return changes

/-- Offer the same abbreviations the compiler resolves in this file. -/
private def Index.localCalls (idx : Index) (prefixes : Array (Nat × String)) : Std.HashMap String Symbols := Id.run do
  let mut families : Std.HashMap String Symbols := {}
  if prefixes.isEmpty then return families
  for (key,c) in idx.calls.own do
    if c.qualifier.isEmpty then continue
    let some s := idx.globals[key]? | continue
    let name := key.extract ⟨c.qualifier.utf8ByteSize⟩ key.endPos
    let .ok (chosen,_) := idx.calls.namespaceTarget c.qualifier name | continue
    if chosen == key then
      let names := families.getD c.qualifier {}
      families := families.insert c.qualifier (names.insert name {s with name})
  return families

private def Index.framePath (i : Index) (p : Core.Proc) := i.files.getD p.origin p.origin

def Index.fileFrame? (i : Index) (p : Core.Proc) : Option (Core.Proc × Symbol) := do
  let s ← i.globals[p.sourceName]?
  guard (s.location.any (·.uri == i.doc.uri) && i.framePath p == i.doc.path)
  return (p,s)

/-- A lifted worker and its parent share the instantiating module. -/
def workerBodies (procs : List Core.Proc) : Thunk (Std.HashMap BodyKey Core.Proc) :=
  .mk fun _ => Analysis.Associations.indexBy (fun p => (p.origin,p.sourceName)) id procs

open Surface.Frame in
/-- The statement identity names the first body row. Read the complete
    header so a mode word can also be a parameter, as in `syntax place`. -/
private def Document.fragmentNames (d : Document) (first : Nat) : Symbols := Id.run do
  for j in [:first-1] do
    let line := first-1-j
    let row := d.row line
    let k := Logical.nameIndex row
    unless row[k-1]?.any (·.text == "fragment") do continue
    let (ts,_) := Surface.Authoring.continuedRow d.rows (line-1)
    let item : Surface.Parse (String × Symbol) := do
      let start ← get
      let input ← DeclarationFamily.formal true
      let i := start.pos + (DeclarationFamily.mode? ts[start.pos]!.text).isSome.toNat
      let name := if ts[i]!.text == "{" then ts[i+1]! else ts[i]!
      let key := Family.roleKey input.key
      return (key,{d.symbol name .variable key with name := name.text})
    let read : Surface.Parse (Array (String × Symbol)) := do
      discard (Surface.Parser.memberName "a template")
      let paren ← Surface.accept "("
      if paren && (← Surface.accept ")") then return #[]
      if !paren && !(← DeclarationFamily.moreParameters true) then return #[]
      Family.series item (DeclarationFamily.moreFormals true paren)
    let .ok (names,_) := read.finish {path := d.path,tokens := ts,pos := k} | continue
    return Std.HashMap.ofList names.toList
  return {}

/-- A whole name supplied by a fragment binds its placeholder inside the
    worker. An independently captured place retains its lexical name. -/
private def Index.bindWorker (i : Index) (owner : Symbol) (inside : Range)
    (inner : Array Binding) : Index := Id.run do
  let bind := fun i : Index => i.withLocals (inner.foldl Bindings.push i.locals)
  let some info := i.supplied? owner | return bind i
  let operands := info.fragment.get.fold (init := i) fun idx name arg =>
    if arg.placeType?.isSome && (idx.localKind? .variable inside.start name).isNone then
      let operand := {arg with name}
      (idx.bind operand operand.range).bind operand inside else idx
  let i := bind operands
  let mut idx := i
  for (name,placeholder,supplier) in info.binders do
    let key := Surface.Frame.Family.roleKey placeholder
    let some b := (i.locals.getD name []).head? | continue
    if b.symbol.worker? != owner.worker? then continue
    idx := idx.bind {b.symbol with name := placeholder} b.scope
    -- Bare names still select the fragment's nearest lexical input.
    let own ← if supplier == .lexical then pure (some b.symbol) else do
      -- Read the introducing scope, skipping copies of an outer
      -- binding installed at a later worker's header.
      let nearest := fun scope => (i.locals.getD name []).find? fun a =>
        a.symbol.worker?.isSome && a.symbol.kind == .variable &&
        a.scope.start.line ≤ a.symbol.range.start.line &&
        contains a.scope owner.range.start && i.inputOwner a == scope
      let prior := nearest .lexical
      let bare := prior <|> if supplier matches .fragment _ then nearest .caller else none
      if let some a := bare then idx := idx.bind a.symbol b.scope
      pure (prior.map (·.symbol))
    if name == key then continue
    idx := idx.bind {b.symbol with name := key} b.scope
    let some s := info.fragment.get[name]? | continue
    if own.isNone || s.name != name then
      idx := idx.bind {(own.getD s) with name := s.name} b.scope
  return idx

private def Index.workerSites (indexed headers : Index) (ordered : List (Core.Proc × Symbol))
    (lifted : Thunk (Std.HashMap BodyKey Core.Proc)) : FrameSites := Id.run do
  let doc := indexed.doc
  let body? (issuer : String) (x : Source.ScopedPlace) : Option (Core.Proc × Range) := do
    let ((line,column),_) ← x.call?
    let child ← lifted.get[(issuer,x.slot)]?
    let inside : Range := ⟨doc.start ((Surface.Site.atPosition line column).token ""),
      doc.start ((Surface.Site.atPosition x.start.1 x.start.2).token "")⟩
    return (child,inside)
  let mut idx := indexed
  let mut prior : Option (Range × Thunk FrameSource) := none
  let mut last := doc.map.position doc.map.source.endPos
  for (p,s) in ordered do
    -- A slot may repeat the procedure name. Its scope and declaration
    -- search both begin after the authored name.
    let slots : Range := ⟨s.location.get!.range.end,last⟩
    last := s.range.start
    -- A family body can be followed by many instantiations. Reuse
    -- the first worker's closing boundary when reading its siblings.
    let (slots,source) := match prior.filter (·.1.start == slots.start) with
      | some (scope,src) => (scope,src.get)
      | none => (slots,doc.frameSource slots)
    let (next,scope) := idx.frameSlots p slots source headers s
    idx := next
    prior := some (scope,if scope.end == slots.end then .pure source else .mk fun _ => doc.frameSource scope)
    let xs := headers.lowered.get.places.getD (p.origin,p.sourceName) []
    for x in xs do
      if Identifier.privateName x.name then continue
      let some (child,inside) := body? p.origin x | continue
      idx := (idx.frameSlots child inside (doc.frameSource inside) headers s true).1
  -- Install all lexical scopes before resolving a generated name in any
  -- body. Nested workers can shadow an enclosing worker's input.
  let mut bodies := #[]
  for ((issuer,_),xs) in headers.lowered.get.fragments.get do
    for x in xs do
      let some (child,inside) := body? issuer x | continue
      let vars := (idx.supplied.get[(doc.uri,x.site.1,child.name)]?).bind (·.caller?)
      let row := (Surface.Authoring.continuedRow doc.rows (x.site.1-1)).1
      let ts := vars.elim row fun env => (workerTerms env row).map (fun t => expandPlace env t true)
      let inner := headers.scopedSlots child ts 0 {} none false (some x)
      let some w := inner.back? | continue
      idx := idx.bindWorker w.symbol inside inner
      idx := (doc.wordIn? w.symbol.range).elim idx fun t => idx.authored doc w.symbol t w.symbol.range
      bodies := bodies.push (w,child,inside)
  -- Bind call labels before indexing the bodies that contain those calls.
  for (w,child,_) in bodies do
    idx := (idx.frameSlots child w.scope (doc.frameSource w.scope) headers w.symbol).1
  for (w,child,inside) in bodies do
    idx := (idx.frameSlots child inside (doc.frameSource inside) headers w.symbol true).1
  return idx.sites.get

/-- Validation and the outline use the headers. Share the checked body
    scopes when a navigation request first needs them. -/
def Index.frames (index : Index) (procs : List Core.Proc) (prefixes : Array (Nat × String)) : Index := Id.run do
  let doc := index.doc
  let own := procs.filterMap index.fileFrame?
  let headers := {index with prefixes,families := index.localCalls prefixes}
  let mut idx := headers
  let eof := doc.map.position doc.map.source.endPos
  let mut bounds : Range := ⟨eof,eof⟩
  let ordered := own.mergeSort (fun a b => b.2.range.start < a.2.range.start)
  for (p,s) in ordered do
    -- Instances of one generated declaration share the whole body.
    bounds := if s.range.start == bounds.start then bounds else ⟨s.range.start,bounds.start⟩
    idx := idx.add p.sourceName {s with range := bounds}
  let sites := Thunk.mk fun _ =>
    let issued := if index.issued.isEmpty then [] else procs.filterMap fun p => do
      let names ← index.issued[p.origin]?
      return (p,← names[p.name]?)
    let rows := if issued.isEmpty then ordered else
      (ordered ++ issued).mergeSort (fun a b => b.2.range.start < a.2.range.start)
    idx.workerSites headers rows (workerBodies procs)
  return {headers with globals := idx.globals,sites}

/-- Bind both the file-wide alias and the single occurrence of its path.
    The first token is the search word even for a quoted relative path. -/
def Index.importModule (i : Index) (entry : Source.FileImport) (alias : String) (s : Symbol) : Index :=
  let d := i.doc
  let row := d.row entry.line
  let j := Analysis.partitionPoint row (·.column < entry.column)
  let path := if entry.relative then row[j]?.map (fun t => (t,t))
    else d.nameSpan? entry.name (entry.line-1) j
  let paths := match path with
    | some ts =>
      let span := d.span ts
      i.modulePaths.insert span.start ⟨{s with name := ts.1.text},span⟩
    | none => i.modulePaths
  {i with modulePaths := paths,sites := (i.bind {s with name := alias} d.fileScope).sites}

open Surface.Frame.Logical in
private def Document.inputSymbol? (d : Document) (line : Nat) : Option (Token × Symbol) := do
  let row := d.row line
  let first := nameIndex row-1
  guard (first < row.size && !isDefaults row)
  let k := (Surface.Frame.Template.entry row first).1
  guard (k < row.size)
  let (_,t) := Surface.Frame.Template.entry row k
  let display : Thunk Presentation := .mk fun _ =>
    let (ts,_) := Surface.Authoring.continuedRow d.rows (line-1)
    let a := Document.offset d.map (d.start row[first]!)
    let b := Document.offset d.map (d.stop ts.back!)
    {detail := d.map.source.extract a b}
  return (t,{name := t.unquoted.text,kind := .interface,location := some (d.atSpan (t,t)),presentation := display})

private def inputHeader (kind : String) :=
  kind matches "fn" | "proc" | "signature" | "extern" | "asm" | "ambient"

private abbrev InputForm := Array Token × Array (Token × Token × Bool)

open Surface.Frame.Logical in
/-- A prefixed group binds at its prefix. An anonymous group or whole
    signature binds its supplied places at the signature name. -/
private def Document.inputSites (d : Document) (row : Array Token) (worker : Bool)
    (generated := false) (keyword? : Option Nat := none) : InputForm := Id.run do
  let row := if generated then Surface.Frame.rowTemplate row else row
  let ts := if keyword?.isSome then row else workerHeader row
  let body := (bodyMarker? ts).getD ts.size
  let arg := match keyword? with
    | some column => Analysis.partitionPoint ts fun t => t.line == ts[0]!.line && t.column ≤ column
    | none => d.inputStart ts body
  let whole := worker && ts[arg]?.any (·.text == ":")
  let direct := !ts[arg]?.any (·.text == "(")
  let mut sites := #[]
  for j in [arg:body] do
    let start := whole && j == arg
    unless start || (ts[j]!.text == ".." && (direct || (ts[j-1]!.text matches "(" | ","))) do continue
    let flat := start || !ts[j+2]?.any (·.text == ":")
    let k := if flat then j+1 else j+3
    if k < ts.size then
      let (target,extra) := signatureAt ts k
      sites := sites.push (target,ts[k+extra]!,flat)
  let computed := generated && ts.any (fun t => t.text.contains '{') arg body
  return (if computed then ts.extract arg body else #[],sites)

open Surface.Frame.Logical in
private def suppliedNames (scope : Surface.Frame.HeaderScope) (frame : Source.Signature) (t : Token) : List String := Id.run do
  let some sig := signatureFor? scope.signatures scope.defaults t | return []
  if sig.names.isEmpty && sig.tokens[1]?.any (·.text == "<captured>") then
    let some (.ok ps) := scope.defaults.groups.at? sig.tokens[2]! | return []
    return inputRoots ps.val
  let labels := Surface.Frame.inputLabels frame.logical
  return sig.names.map fun n => (Surface.Frame.inputLabel labels n).takeWhile (· != '.')

open Surface.Frame in
/-- A quote protects the root from a same-named family parameter.
    A supplied argument may itself be quoted or name an import. -/
private def signatureKey (env : Substitution.Bindings) (t : Token) :=
  let raw := t.constructorName.elim t.text (fun root => root ++ t.text.dropWhile (· != '.'))
  Source.labelPath (if raw.contains '.' then Substitution.text raw env else bindName env raw)

open Surface.Frame in
/-- Signature capture uses coordinates in the expanded program. Replay
    the substitutions preceding this token, including indentation edits. -/
private def suppliedToken (expansion : Option Expansion) (line : Nat) (t : Token) : Token := Id.run do
  let some site := expansion.bind (·.site? line) | return t
  let offset := site.changes.foldr (fun edit p =>
    Replacement.original ⟨edit.start,edit.inserted,edit.removed⟩ p) (t.column-1)
  return (Surface.Site.atPosition line (offset+1)).token (signatureKey site.caller t)

open Surface.Frame in
/-- An implicit fragment local permits the quoted spelling as well.
    Keep the hidden root to match the emitted slot, or the author's
    visible spelling to navigate its uses. -/
private def workerVars (site : RowOrigin) (hidden : Bool) :=
  site.caller.fold (init := site.caller) fun vars key slot =>
    let input := site.fragment.bind (·.keys[key]?)
    if input.any (·.declared) then
      let value := if hidden then privateSymbol slot else Source.memberName key
      let vars := vars.insert key value
      if key.front == '`' then vars else vars.insertIfNew ("`" ++ key ++ "`") value
    else if hidden then vars else
      let visible := (input.bind (·.marks.lookup 0)).bind (·.word? slot)
      visible.elim vars fun label => vars.insert key (Source.memberName label)

/-- A caller's named arguments and the callee's slots agree on the
    defining header, including when it uses several input signatures. -/
def Index.suppliedSites (idx : Index) (units : List Source.Module) (docs : Std.HashMap String Document)
    (scopes : List (Std.HashMap String α))
    (frames : α → Source.Bodies.Headers × Option Surface.Frame.Expansion)
    (worker : String → String → String := fun _ => id) : SuppliedSites := Id.run do
  let mut entries := {}
  let mut forms : Std.HashMap (String × Nat) InputForm := {}
  let mut fragments : Std.HashMap Nat (Thunk Symbols) := {}
  -- The caller can be in another file. Its private place carries the
  -- type of the selected operand for this invocation.
  let projections := memoize fun _ => Id.run do
    let mut out : Std.HashMap (String × String × String) String := {}
    for u in units do
      for d in u.declarations do
        let some p := d.procedure | continue
        let name := Identifier.short (d.sourceName?.getD (Source.Targets.name p.name))
        for x in d.scopedPlaces?.getD [] do
          if let some ty := x.projectionType? then
            out := out.insert (u.file.getD idx.doc.path,name,x.name) ty
    return out
  for scope in scopes do
    for (file,src) in scope do
      let (headers,expansion) := frames src
      let copies : Thunk (Std.HashMap (Nat × String) Nat) := memoize fun _ => Id.run do
        let some e := expansion | return {}
        let mut rows := {}
        for j in [:e.sites.size] do
          let site := e.sites[j]!
          unless site.statement?.any (·.1 == idx.doc.path) do continue
          let some (column,_) := idx.lowered.get.workerHeaders.get[site.number]? | continue
          let env := workerVars site true
          for t in workerTerms env (idx.doc.row site.number) do
            if t.column ≥ column then break
            let key := Surface.Frame.bindName env t.text
            if Identifier.privateName key then rows := rows.insertIfNew (site.number,key) j
        return rows
      for (n,h) in headers do
        let some proc := h.declaration.procedure | continue
        let site := expansion.bind (·.site? n)
        let some doc := docs[(site.bind (·.file)).getD file]? | continue
        let line := site.elim n (·.number)
        let caller := (site.filter generated).map (·.caller)
        let env := caller.getD {}
        let defaults := h.headers.defaults
        let name := Identifier.short (Source.Targets.name proc.name)
        let issued := idx.lowered.get.fragments.get.getD (file,name) []
        if issued.isEmpty && caller.isNone && h.headers.signatures.isEmpty && defaults.issuer?.isNone &&
            defaults.groups.own.isEmpty && defaults.groups.inherited?.isNone then continue
        let pos := (doc.uri,line)
        let form := match (if env.isEmpty then none else forms[pos]?) with
          | some cached => cached
          | none =>
            let (ts,_) := Surface.Authoring.continuedRow doc.rows (line-1)
            doc.inputSites ts true (!env.isEmpty)
        unless env.isEmpty do forms := forms.insertIfNew pos form
        let scope := h.headers
        let readAt (doc : Document) (n line : Nat) (env : Surface.Frame.Substitution.Bindings)
            (frame : Source.Signature) (form : InputForm) := Id.run do
          let (args,groups) := form
          let mut fields : Std.HashMap String Location := {}
          let mut binders := #[]
          unless args.isEmpty do
            let (words,_) := declarations args 0 args.size (expand := expandPlace env)
            for (name,(t,_)) in words do
              if t.text.contains '{' && !groups.any (fun g => g.1.column == t.column && g.1.line == t.line) then
                fields := fields.insert name (doc.atToken t)
                if t.text.front == '{' && t.text.back == '}' then binders := binders.push (name,t.text)
          for (t,last,flat) in groups do
            unless flat do continue
            let supplied := suppliedToken expansion (t.line + n - line) t
            let loc := doc.atSpan (t,last)
            for name in suppliedNames scope frame supplied do
              if startsName name then fields := fields.insert name loc
          return (fields,binders)
        let key := if site.any (fun s => s.file.any (· != file)) then worker file name else name
        let read := readAt doc n line env
        let (fields,_) := read h.frame form
        for x in issued do
          let some ((line,column),frame) := x.call? | continue
          let d := idx.doc
          let (ts,_) := Surface.Authoring.continuedRow d.rows (line-1)
          let some j := copies.get[(x.site.1,x.name)]? | continue
          let some origin := expansion.bind (·.site? (j+1)) | continue
          let some (_,first) := origin.statement? | continue
          let args := fragments.getD first (.mk fun _ => d.fragmentNames first)
          fragments := fragments.insertIfNew first args
          let typed := memoize fun _ => args.get.map fun _ s =>
            let ty := do
              guard ((origin.fragment.bind (·.keys[s.name]?)).any Surface.Frame.LocalKey.declared)
              let raw ← origin.caller[s.name]?
              let formal ← projections.get[(file,name,Surface.Frame.privateSymbol raw)]?
              idx.calls.storageType? formal
            ty.elim s s.withPlace
          let env := workerVars origin false
          let (places,binders) := readAt d (j+1) x.site.1 env frame (d.inputSites ts true true (some column))
          let binders := binders.map fun (name,placeholder) =>
            let input := origin.fragment.bind (·.keys.find? placeholder)
            let home := ((input.bind (·.modules.lookup 0)).bind (·.inputs?)).map (·.definition)
            let supplier : InputOwner := if home == origin.statement? then .lexical else
              home.elim .caller .fragment
            (name,placeholder,supplier)
          entries := entries.insert (d.uri,x.site.1,worker file x.slot)
            ⟨places,some env,"",frame.logical,(fun _ _ => {}),typed,binders⟩
        let nested := doc.uri == idx.doc.uri &&
          (idx.lowered.get.places[(file,name)]?).any (fun xs => xs.any (·.call?.isSome))
        if fields.isEmpty && caller.isNone && !nested then continue
        -- Keep the signature scope only for bodies that have local workers.
        let localFields := if !nested then fun _ _ => {} else fun (at_ : Nat × Nat) frame =>
          let (ts,_) := Surface.Authoring.continuedRow doc.rows (at_.1-1)
          (read frame (doc.inputSites ts true caller.isSome (some at_.2))).1
        entries := entries.insert (doc.uri,line,key) ⟨fields,caller,h.qualifier,h.frame.logical,localFields,.pure {},#[]⟩
  return entries

open Surface.Frame.Logical in
/-- Read signature names in expansion order. Each instance sees prior
    declarations, including private ones issued here by another file. -/
private def Index.inputLabels (idx : Index) (imported? : Option SymbolLookup)
    (expansion? : Option Surface.Frame.Expansion) (docs : String → Option Document) : FrameSites := Id.run do
  let workers := idx.lowered.get.workerHeaders.get
  let mut authored : List (Token × Binding) := []
  let mut known : Symbols := {}
  let mut bindings : List Binding := []
  let mut issued : Std.HashMap Nat (List Surface.Frame.RowOrigin) := {}
  for site in (expansion?.map (·.sites)).getD #[] do
    unless generated site do continue
    let line := site.instance?.elim site.number (·.line)
    if line != site.number && !site.file.any (· != idx.doc.path) then
      issued := issued.insertIfNew site.number []
    issued := issued.alter line fun rows => some (site :: rows.getD [])
  let mut next := 0
  for j in [:idx.doc.rows.size] do
    if j < next then continue
    let rows := issued.getD (j+1) [{number := j+1}]
    for copies in rows.reverse.splitBy (fun a b => a.file == b.file && a.number == b.number) do
      let some site := copies.head? | continue
      let some d := site.file.elim (some idx.doc) docs | continue
      let row := d.row site.number
      let i := nameIndex row-1
      let some head := row[i]? | continue
      let kind := if site.caller.isEmpty then head.text else
        (Surface.Frame.Substitution.keyword site.caller none row i).2
      let local_ := d.uri == idx.doc.uri
      let keyword? := if local_ then (workers[site.number]?).map Prod.fst else none
      let kind := if keyword?.isSome then "fn" else kind
      unless inputHeader kind do continue
      let signature := kind == "signature"
      if !signature && (!local_ || (known.isEmpty && imported?.isNone)) then continue
      let decl := if signature then d.inputSymbol? site.number else none
      let mut uses := #[]
      if local_ then
        let (ts,stop) := Surface.Authoring.continuedRow d.rows (site.number-1)
        if j+1 == site.number then next := stop
        uses := (d.inputSites (Surface.Frame.rowTemplate ts) (!signature) false keyword?).2
      for (t,last,_) in decl.elim uses (fun (t,_) => uses.push (t,t,false)) do
        let root := t.tagName.takeWhile (· != '.')
        let composed := t.text.contains '{'
        let dynamic := composed || copies.any (·.caller.contains root)
        let span := d.span (t,last)
        let word := if local_ && dynamic then d.wordIn? (d.span (last,last)) else none
        for key in if dynamic then copies.map (fun c => signatureKey c.caller t) else [t.unquoted.text] do
          let name := decl.bind fun (tok,s) => if tok.toSite == t.toSite then
            some {s with name := key,target := instanceName d idx.doc.uri key} else none
          let some sym := name <|> known[key]? <|> imported?.bind (· key) | continue
          known := known.insert key sym
          unless local_ do continue
          let b : Binding := ⟨sym,span⟩
          if word.isNone || !composed then bindings := b :: bindings
          if let some w := word then authored := (w,b) :: authored
  -- A shared spelling selects its first instance. Each concrete name
  -- still keeps references to that instance's distinct target.
  let sites := authored.foldl (fun i (w,b) => i.authored idx.doc b.symbol w b.scope) idx
  return {sites.sites.get with locals := bindings.foldl Bindings.push sites.locals}

/-- Import and re-export aliases retain the provider's physical key. -/
def signatureNames (caller : Source.FileNames) (scopes : Thunk (List Source.FileNames)) :
    String → Option String :=
  let names : Thunk (Std.HashMap String String) := .mk fun _ =>
    scopes.get.foldl (fun m s => s.own.templates.fold (fun m n id => m.insert id n) m) {}
  fun key => do
    let id ← caller.templates[Surface.Frame.Logical.publicKey key]?
    let n ← names.get[id]?
    return n.drop (Surface.Frame.Logical.publicKey "").length

/-- In `import p (read as fetch)`, `read` selects `fetch` only at
    that token. Elsewhere the caller can declare its own `read`. -/
def Index.importLabels (idx : Index) (edges : Array (Source.FileImport × String))
    (inputs? : Option Source.InputTemplates) (docs : String → Option Document)
    (expansion? : Option Surface.Frame.Expansion) (declared : String → Option String) : Thunk FrameSites := .mk fun _ => Id.run do
  let imported? : Option SymbolLookup := inputs?.map fun groups key => do
    let f ← groups.declaration? (none,key)
    guard f.signature?.isSome
    let (file,line,_) := f.declarationSite
    let doc ← docs file
    let (_,s) ← doc.inputSymbol? line
    let name := if f.sourceSite?.isNone then s.name else (declared key).getD s.name
    let origin := (docs f.file).elim f.file (·.uri)
    return {s with name := key, target := instanceName doc origin name}
  let sites := idx.inputLabels imported? expansion? docs
  let mut bindings := sites.locals
  let mut last := 0
  for (entry,_) in edges do
    if entry.line ≤ last || entry.selected.all (fun (key,alias) => key == alias && imported?.isNone) then continue
    let (ts,stop) := Surface.Authoring.continuedRow idx.doc.rows (entry.line-1)
    last := stop
    let mut selecting := false
    for k in [:ts.size] do
      let t := ts[k]!
      if t.text == "(" then selecting := true
      else if t.text == ")" then selecting := false
      else if selecting && nameToken t then
        let renamed := ts[k+1]?.any (·.text == "as")
        let key := (if renamed then ts[k+2]! else t).unquoted.text
        let s? := match idx.globals[key]? with
          | some s => if renamed then some s else none
          | none => imported?.bind (· key)
        let some s := s? | continue
        bindings := bindings.push ⟨{s with name := t.unquoted.text},idx.doc.span (t,t)⟩
  return {sites with locals := bindings}

/-- Only the import reader knows which logical row is a module header. -/
def Document.moduleHeader? (doc : Document) (info : Source.ImportHeader) : Option Symbol := do
  let (name,line) ← info.module?
  let ts ← doc.nameSpan? name (line-1) 1
  return doc.symbolAt name ts .module ("module " ++ name)

def Document.fileModule (doc : Document) (name : String) : Symbol :=
  let t := (Surface.Site.atPosition 1 1).token ""
  {doc.symbolAt name (t,t) .module ("module " ++ name) with target := doc.path}

def moduleHeader (s : Option Symbol) : Std.HashMap Position Binding :=
  s.elim {} fun sym => ({} : Std.HashMap Position Binding).insert sym.range.start ⟨sym,sym.range⟩

/-- Bind each qualifier to its captured file and, when present, the
    declared module name. A file without a module opens at its start. -/
def fileModules (doc : Document) (input : Source.Files) (docs : Std.HashMap String Document)
    (edges : Array (Source.FileImport × String)) : Index := Id.run do
  let header := fun (d : Document) => input.preambles[d.path]?.bind d.moduleHeader?
  let mut idx : Index := {doc,modulePaths := moduleHeader (header doc)}
  for (entry,path) in edges do
    let some alias := entry.alias | continue
    let some other := docs[path]? | continue
    idx := idx.importModule entry alias ((header other).getD (other.fileModule entry.name))
  return idx

def physical (doc : Document) (files : Std.HashMap String String)
    (library? : Option _root_.System.FilePath := none) : IO Index := do
  let providers ← Surface.ModuleGraph.providerPaths library?.toList files
  let input ← Source.loadEntry doc.path files.toList providers
  let docs := Std.HashMap.ofList (input.sourceTexts.map fun (path,src) =>
    (path,if path == doc.path then doc else Document.parse path src))
  let names := input.names.getD doc.path {}
  let edges := input.importsAt doc.path doc.map.source
  let imports := fileModules doc input docs edges
  let idx : Index := {
    doc,sites := imports.sites,modulePaths := imports.modulePaths
    files := Analysis.toMapArray input.sourcePaths fun path => (path,path)}
  let env ← IO.ofExcept (input.authoringScope doc.path)
  let calls := env.calls
  let authored := Surface.Driver.AuthoredFrames.ofFiles input calls
  let idx := {idx with calls,shapes := env.shapes,typeNames := (Surface.Driver.fileTypeNames input calls).bindings}
  let idx := idx.headers docs (authored.declared names) authored.entries
  let units ← match input.modules with
    | .error e => return {idx with error := some e}
    | .ok modules => pure modules
  let declarations := Frontend.declarations units
  match declarations with
  | .error e => return {idx with error := some e}
  | .ok decls =>
    let raw := input.preparedFrames.getD doc.path {}
    let prefixes := doc.headerNamespaces doc.path raw.headers raw.expansion
    let idx := idx.frameTypes docs units decls.program.records doc.path names fun file =>
      (input.preparedFrames[file]?).bind (·.expansion)
    let declared := signatureNames names (.mk fun _ => input.names.toList.map Prod.snd)
    let idx := idx.bodyUses units doc.path (!prefixes.isEmpty)
    let idx := {idx with
      sites := idx.importLabels edges env.inputs? (fun key => docs[key]?) raw.expansion declared
      supplied := idx.suppliedSites units docs [input.preparedFrames] fun s => (s.headers,s.expansion)}
    match Core.check decls.program with
    | .error e => return {idx.frames decls.program.procs prefixes with error := some e}
    | .ok checked => return idx.frames (checked.procs.map (·.decl)) prefixes

end Vive.Editor
