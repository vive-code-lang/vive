-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unique
import Vive.Identifier.Fresh
import Vive.Identifier.Qualified
import Vive.Source.FrameMarkers
import Vive.Frontend.Header
import Vive.Surface.Spelling
import Vive.Core.Requirements.Predicate
import Vive.Source.Targets
import Vive.Surface.Frame.Family.Collection
import Vive.Surface.Frame.CallScope
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.PlaceBinding
import Vive.Surface.Frame.OperationSyntax
import Vive.Surface.Driver.SignatureJson
import Vive.Surface.Driver.Origins

namespace Vive.Surface.Driver
open Lean Frame

private def modeName : CallMode → String
  | .read => "read"
  | .frame => "frame"
  | mode => mode.parameter

private abbrev Paths := Std.HashMap String (List String)

private def displayPlace (text : String) := (text.dropPrefix? anonymousResult).elim text Substring.toString

private def spelling (paths : Paths) (name : String) : String :=
  match paths[name]? with
  | some path => ".".intercalate path
  | none => displayPlace name

private def arguments (c : Callable) (paths : Paths) (defaults : Std.HashMap String Int) : List String := Id.run do
  let inputs := c.inputs
  let root? := fun (f : Source.Formal) => paths[f.name]?.bind List.head?
  -- A range cannot move an existing place. Spell out its whole group.
  let taken : Std.HashSet String := if paths.isEmpty then {} else
    .ofList (inputs.filterMap fun f => if c.mode f == .take then root? f else none)
  let mut args : Array String := #[]
  let mut named := false
  for f in inputs do
    if defaults.contains f.name then
      named := true
      continue
    if let some root := (root? f).filter (fun r => defaults.isEmpty && !taken.contains r) then
      let group := ".." ++ spellName root
      if args.back? != some group then args := args.push group
    else
      let mode := (c.mode f).argument
      let name := spellPlace (spelling paths f.name)
      let operand := if mode.isEmpty then name else mode ++ " " ++ name
      args := args.push (if named then name ++ ": " ++ operand else operand)
  return args.toList

@[inline] def displayType (ty owner : String) :=
  if ty.utf8ByteSize ≤ Core.TypeExpr.parameterPrefix.utf8ByteSize || !ty.contains '#' then ty
  else (ty.replace Core.TypeExpr.parameterPrefix "").replace Core.TypeExpr.nominalPrefix owner

private def display (paths : Paths) (name ty : String) (owner := "") :=
  let ty := displayType ty owner
  let ty := if paths.isEmpty then ty else
    -- A private type can contain a package version before the lender.
    let last := ty.toSubstring.takeRightWhile (· != '@')
    if last.startPos == 0 then ty else
      let at_ := ty.prev last.startPos
      ty.extract 0 at_ ++ mapAnchors (ty.extract at_ ty.endPos) (spelling paths)
  (spelling paths name,ty)

private def slot (paths : Paths) (owner : String) (f : Source.Formal) :=
  display paths f.name (f.type.getD "?") owner

/-- Keep the caller's type aliases and lenders while spelling structural
    loans and dimensions as in an ordinary function. -/
private def logicalType (ty : String) : String := Id.run do
  unless ty.contains '<' do return ty
  if ty.back == '>' then return render ty.length ty
  let tail := ty.toSubstring.takeRightWhile (· != '>')
  let t := ty.extract 0 tail.startPos
  return render t.length t ++ tail.toString
where
  render : Nat → String → String
    | 0, s => s
    | fuel+1, s => Id.run do
      if s.back != '>' then return s
      let head := s.takeWhile (· != '<')
      let .ok args := Core.TypeExpr.applicationArgs s head | return s
      let args := args.map (render fuel)
      match head, args with
      | "ref", [t] => return "&" ++ t
      | "slice", [t] => return t ++ "[]"
      | "array", [t,n] => if n != "prefix" then return t ++ "[" ++ n ++ "]"
      | _, _ => pure ()
      return head ++ "<" ++ ",".intercalate args ++ ">"

private def entryText (paths : Paths) (owner : String) (physical : Bool) : Source.Field → String
  | .slot f =>
    let (name,ty) := slot paths owner f
    let place := name ++ (if f.live then "" else "?") ++ (if f.type.isSome then ":" ++ ty else "")
    if physical || f.byValue then " ".intercalate (f.mode.words place) else place
  | .group n | .capability n => n

private def exitText (paths : Paths) (owner token : String) : String :=
  if paths.isEmpty then displayType (displayPlace token) owner else
    match Source.annotation? token with
    | none => spelling paths token
    | some (name,raw) =>
      let (name,ty) := display paths name raw owner
      name ++ ":" ++ ty

/-- Keep a worker call distinct from operations and contextual constructors.
    Quote the selector before any explicit type arguments. -/
def quotedWorker? (name : String) (empty conflict : Bool) : Option String := do
  let generic := name.back == '>'
  let stem := if generic then Source.Targets.name name else name
  let member := Identifier.qualified stem
  let builtin := if member.isSome then qualifiedIntrinsic name || name.endsWith ".from_bits"
    else if generic then empty && (Source.LayoutQuery.fromCall? stem).isSome
    else valueIntrinsic name
  guard (conflict || builtin)
  let key := match member with
    | none => "`" ++ stem ++ "`"
    | some (root,selector) => spellPlace root ++ ".`" ++ selector ++ "`"
  return if generic then key ++ name.drop stem.length else key

private def templates (target : String) (c : Callable) (paths : Paths) (defaults : Std.HashMap String Int)
    (success : List Source.Formal) (tag : Bool) (frameName? : String → Option String) :
    List (String × String) := Id.run do
  let name := if c.typeParams.isEmpty then target
    else target ++ "<" ++ String.intercalate "," c.typeParams ++ ">"
  let call := fun target args => target ++ "(" ++ String.intercalate ", " args ++ ")"
  let fresh := if c.frame.ok.fields.contains anonymousResult then
    let root := fun n => (paths[n]?.bind List.head?).getD n
    Identifier.fresh (.ofList (c.frame.formals.map fun f => (root f.name,()))) '_' "result"
  else ""
  let destination := fun (f : Source.Formal) => if f.name == anonymousResult then fresh else spelling paths f.name
  -- Displayed names can include a module qualifier or hide a borrowed layout.
  let operands : Option (List String) := c.frame.entry.mapM fun
    | .group w => Source.frameLabel? frameName? (w.drop 1) fun key _ => key
    | f => some (frameOperand (spellPlace ∘ destination) f)
  let plain := spellTarget name
  let explicit := ("explicit", "invoke " ++ call plain (operands.getD [".."]) ++ " else refused")
  unless c.layout.slots?.isSome do return [explicit]
  let outputs := success.map destination
  let args := arguments c paths defaults
  let target := (quotedWorker? name args.isEmpty (tag || (outputs.isEmpty && Frame.primitiveName name))).getD plain
  let expr := call target args ++ "?"
  if outputs.isEmpty then return [("statement",expr),explicit]
  -- A returned take may use the same role as its input. Bind a fresh
  -- local for := and keep its original place for assignment.
  let mut used := Std.HashMap.ofList (c.inputs.map fun f => ((paths[f.name]?.bind List.head?).getD f.name, ()))
  let mut bindings := #[]
  for output in outputs do
    let localName := Identifier.fresh used '_' (output.replace "." "_")
    bindings := bindings.push (spellName localName)
    used := used.insert localName ()
  return [("binding",String.intercalate ", " bindings.toList ++ " := " ++ expr),
          ("assignment",String.intercalate ", " (outputs.map spellPlace) ++ " = " ++ expr),explicit]

/-- Inspect the declared types even when displaying a closed instance. -/
private def shownOrigins (scope : Callables) (target : String) (c : Callable) : Callable := Id.run do
  if c.frame.logical.isNone then return c
  let d := if target.contains '<' then (scope.find? (Source.Targets.name target)).getD c else c
  let .ok aliases := scope.aliasScope.elim (pure {}) (·.get) | return c
  let .ok args := Frontend.Header.arguments aliases.resolve d.typeParams "" d.frame | return c
  let some frame := exactLoanFrame? c.frame (Frontend.Header.resultOrigins d.frame args) | return c
  return {c with frame}

/-- Invert the caller's explicit type bindings. Prefer the shortest visible
    spelling, breaking ties by name when two aliases refer to the same type. -/
def sourceTypeNames (scope : Callables) : TypeNames :=
  Source.preferredNames scope.nominals.bindings

/-- The lexical names of a displayed procedure or whole signature. -/
structure SignatureNames where
  owner? : Option String := none
  visible : TypeBindings := {}
  qualified : Thunk TypeBindings := .pure {}
  hasCase? : Option (Source.Formal → String → Bool) := none

def qualifiedType (qualified : TypeBindings) (owner key label : String) : String :=
  let name := qualified.getD key key
  if name == key then owner ++ label else name

/-- Keep the parameter bare when a selected nominal has the same spelling. -/
def SignatureNames.distinct (labels : SignatureNames) (types : TypeNames) (owner : String)
    (params : List String) : TypeNames :=
  params.foldl (init := types) fun ns n =>
    match labels.visible[n]? with
    | some key =>
      if ns.lookup? key != some n then ns else
      let marked := if key == n then Core.TypeExpr.nominalPrefix ++ key else key
      ns.insert marked (qualifiedType labels.qualified.get owner key n)
    | none => ns

/-- Show the issuer's member labels without exposing internal slot identities.
    The defining file still controls which of these members a caller may name. -/
def displayMembers (frame : Source.Signature) :=
  if !frame.entry.any (· matches .group _) then frame else
    let candidate := fun (s : String) => s.contains '('
    let entry := frame.entry.any fun | .slot f => f.type.any candidate | _ => false
    if entry || frame.ok.fields.any candidate || frame.err.fields.any candidate
    then frame.relabel Frontend.Layouts.memberLabel else frame

def frameSignatureInfo (scope : Callables) (target : String) (c : Callable)
    (types : TypeNames := {}) (labels : SignatureNames := {visible := scope.nominals.bindings})
    (qualify : String → String := id) (lenders? : Option Source.Symbols := none) : SignatureInfo :=
  let orig := c.origin
  let private_ := orig.words.head? == some "private"
  let words := if private_ then orig.words.drop 1 else orig.words
  let c := match lenders? with
    | some roots => {c with frame := withLenders c.frame roots}
    | none => if c.frame.openReceiver?.isSome || words.head? == some "proc" then shownOrigins scope target c else c
  let owner := if c.typeParams.isEmpty && !target.contains '<' then "" else
    let label := labels.owner? <|> orig.file.bind fun f => (_root_.System.FilePath.mk f).fileStem
    label.getD "_source" ++ "."
  let c : Callable := {c with frame := displayMembers c.frame}
  let original := c
  let names := if types.isEmpty then types else labels.distinct types owner c.typeParams
  let c := if types.isEmpty then c else
    {c with frame := (names.signature c.frame).bindFrames names.bindings}
  let paths : Paths := .ofList ((c.frame.logical.bind (·.inputPaths?)).getD [])
  let defaults := Std.HashMap.ofList ((c.frame.logical.bind (·.defaults?)).getD [])
  let typeOf := c.frame.withTypes id
  let results := c.results true (some typeOf)
  let refusal := if c.frame.logical.isNone ∧ c.frame.err = c.frame.ok then results
    else c.results false (some typeOf)
  let tag := labels.hasCase?.any fun hasCase =>
    c.typeParams.isEmpty && !target.contains '.' && match (if types.isEmpty then results else original.successResults) with
      | [value] => hasCase value target
      | _ => false
  let visible := fun f =>
    let (name,ty) := slot paths owner f
    (name,if c.logical then logicalType ty else ty)
  { name := target
    kind := if words.head? == some "extern" then "foreign" else if c.logical then "logical" else "physical"
    scope := if scope.own.contains (Source.Targets.name target) then "local" else "imported"
    public_ := !private_
    file := orig.file.getD "<source>"
    line := orig.number, column := orig.column
    typeParams := c.typeParams
    typeBounds := c.declaredBounds.filterMap fun (k,n) =>
      if c.typeParams.contains n then some (n,(Core.Requirements.propertyOf k).name) else none
    effects := if c.frame.spawn? == some true then ["spawn"] else []
    parameters := c.inputs.map fun f =>
      let (name,ty) := visible f
      ⟨name,ty,modeName (c.mode f),defaults[f.name]?⟩
    success := results.map visible
    failure := refusal.map visible
    -- Strip the state from the issued symbol. A displayed qualifier
    -- can itself name an unrelated frame in the publishing module.
    callTemplates := templates target original paths defaults results tag fun key =>
      let name := (names.lookup? key).getD key
      if labels.visible.contains name then some ("%" ++ qualify name) else none
    physical? := some (Thunk.mk fun _ =>
      let (ok,err) := c.frame.masks typeOf
      let render := exitText paths owner
      ⟨c.frame.entry.map (entryText paths owner (!c.logical)),ok.map render,err.map render⟩) }

def templateInput (input : TemplateInput) (spell : String → String) (bound? : Option String := none) :=
  let (mode,ty) := match input with
    | .text => ("syntax",none)
    | .capture .place => ("place",none)
    | .capture .constant => ("static",none)
    | .capture (.value ty) => ("value",bound? <|> ty.map Subtype.val)
  ("mode",toJson mode) :: Json.opt "type" (ty.map spell)

private def templateParameter (spell : String → String) (f : TemplateFormal) (bound? : Option String) : Json :=
  let default? := if f.input.captured then f.default? else bound?.map spell <|> f.default?
  Json.mkObj <| ("name",toJson f.key) :: templateInput f.input spell bound? ++ Json.opt "default" default?

def reportOpening (facts : Json) (selection : Option PlaceBinding) : Json :=
  selection.elim facts fun op =>
    let path := op.spelling
    let row := if path == op.target.text then facts else facts.setObjVal! "path" path
    match op.names with
    | .fields xs _ => row.setObjVal! "opens" (toJson (xs.map Prod.fst))
    | .alias name => row.setObjVal! "binds" name.text
    | .remaining _ => row

private def groupParameters (inputs : PublishedInputs) (types : TypeNames) (spell : String → String) : Array Json :=
  let known := Logical.indexPlaces inputs.val
  let paths : Paths := .ofList ((Logical.Schema.inputPaths? inputs.val).getD [])
  inputs.val.toArray.map fun p =>
    let (name,ty) := display paths p.name (types.resolve (Logical.Schema.resolveType known p))
    let param : SignatureParameter := ⟨name,spell ty,if p.mode == "" then "read" else p.mode,p.defaultValue?⟩
    reportOpening param.report p.opening?

/-- Read type arguments without treating a literal array length as a
    type. A written input can supply the constructor itself. -/
def typeRoots (types : List String) (input : String → Bool := fun _ => false) : List String :=
  types.flatMap fun t => names t.length (unanchored t)
where
  names : Nat → String → List String
    | 0, _ => []
    | fuel+1, t => Id.run do
      if t.front == '&' then return names fuel (t.drop 1)
      if t.back == ']' then
        let item := (t.toSubstring.dropRightWhile (· != '[')).dropRight 1
        return names fuel item.toString
      let head := Text.before t '<'
      let args := if head == t then [] else (Core.TypeExpr.applicationArgs t head).toOption.getD []
      let name := head.trim
      let kind := Source.memberName name
      if kind == "array" && !input name then
        if let [item,_] := args then return names fuel item
      if kind == "range" && !input name then return []
      return name :: args.flatMap (names fuel)

/-- Physical masks can supply types on either exit. A group keeps its
    marker so a public template can reach the defining layout. Logical
    signatures carry all result types in their entry slots. -/
def frameTypes (s : Source.Signature) (groups := false) : List String :=
  let entries := s.entry.filterMap fun
    | .slot f => f.type
    | .group n => if groups then some n else none
    | _ => none
  let types := fun (e : Source.Exit) => e.fields.filterMap fun w => do
    if Source.hasMarker w '%' || Source.hasMarker w '@' then none
    let (_,ty) ← Source.annotation? w
    guard (ty != "vacant")
    return ty
  Analysis.unique (if s.logical.isSome then entries else types s.ok ++ types s.err ++ entries)

/-- Qualify literal types hidden by parameters. Keep their identities
    and any transparent aliases used in the authored frame. -/
def frameBindings (params : List String) (frame : Source.Signature) (aliases? : Option Core.TypeScope)
    (types : TypeNames := {}) (capture? : Option (String × Thunk TypeBindings) := none) :
    TypeNames × List String := Id.run do
  let capture? := if params.isEmpty then none else capture?
  if capture?.isNone && aliases?.isNone then return (types,[])
  let mut names := types
  let mut used := []
  let slots := frameTypes frame
  for key in typeRoots (if aliases?.isSome then slots else slots.filter (·.contains '#')) do
    if params.contains key then continue
    let root := Core.TypeExpr.nominalKey key
    if let some (owner,qualified) := capture? then
      let label := if key == root then names.getD key key else root
      if key != root || params.contains label then
        names := names.insert key (qualifiedType qualified.get (owner ++ ".") root label)
        used := (Core.TypeExpr.nominalPrefix ++ root) :: used
        continue
    if aliases?.any (fun s => (s.alias? root).isSome) then used := root :: used
  return (names,used)

/-- Private operand names persist in syntax defaults. A protected static
    name also denotes the lexical type in an annotation. Counts are separate. -/
private def templateRoot (f : DeclarationFamily) (p : TemplateFormal) (n : String) : String := Id.run do
  if n.front != '{' then return n
  let root := Text.before n '.'
  let key := Family.roleKey root
  for q in f.parameters do
    if !p.input.captured && q.key == p.key then break
    let lexical := match q.input with
      | .capture .constant => (Family.unbraced q.key).front == '`'
      | .capture _ => !p.input.captured
      | .text => false
    if lexical && Family.roleKey q.key == key then return key ++ n.drop root.length
  return n

/-- Literal annotations belong to the definition. An annotation sees all
    syntax and static inputs. A default sees only earlier ones. -/
private def templateCaptures (f : DeclarationFamily) (defining : TypeBindings) (types : Thunk TypeNames) : TypeBindings := Id.run do
  unless f.statements && !defining.isEmpty && f.parameters.any (·.input matches .capture (.value (some _))) do return {}
  let (vars,captures) := f.parameters.toList.partition fun p => p.input matches .text | .capture .constant
  let slot := fun (p : TemplateFormal) => "{" ++ Family.unbraced p.key ++ "}"
  let mut slots : Substitution.Bindings := .ofList (vars.map fun p => (p.key,slot p))
  let owner : TypeNames := defining
  let mut bound : TypeBindings := {}
  let mut used := []
  for p in captures ++ vars.reverse do
    let raw ← match p.input with
      | .capture (.value (some ty)) => pure ty.val
      | .capture .constant | .text =>
        slots := slots.erase p.key
        if p.input.captured || !used.contains (slot p) then continue
        let some raw := p.default? | continue
        pure raw
      | .capture _ => continue
    -- Inputs.annotation treats a single identifier as a type unless it
    -- names a syntax input. Static inputs substitute inside compound types.
    let atom := Identifier.valid raw
    if atom then
      if let some input := slots[raw]? then
        let literal := p.input.captured && defining.contains raw && vars.any fun q => q.key == raw && q.input.captured
        unless literal do
          used := input :: used
          continue
    let ty := if atom then raw else TypeNames.expandNotation (if slots.isEmpty then raw else Substitution.text raw slots)
    let rename := fun n token =>
      match owner.nominal? (templateRoot f p n) with
      | none => token
      | some symbol =>
        let name := types.get.getD symbol symbol
        let root := Text.before name '.'
        if slots.contains root then "`" ++ root ++ "`" ++ name.drop root.length else name
    let shown := if atom then rename ty ty else TypeNames.mapConstructors rename ty
    -- Follow type defaults. Keep the spelling of operands with no literal type.
    let roots := if !atom && (ty.contains '{' || (shown == ty && ty != raw)) then typeRoots [ty] else []
    if shown != ty || roots.any (fun n => (owner.nominal? n).isSome) then
      bound := bound.insert p.key shown
    used := roots ++ used
  return bound

structure ControlPlan where
  steps : Array Json
  sites : Array (Option (Nat × Array Token))
  reads : List (Nat × String)

/-- The declarations selected by one expansion and each of its nested scopes.
    The review uses these identities internally and publishes the requirements. -/
inductive ExpansionTarget where
  | call (declaration : String × Nat) (scopes : Array (Array (Option ExpansionTarget)))
  deriving BEq

instance : Hashable ExpansionTarget where
  hash | .call declaration _ => hash declaration

structure StepUse where
  row : Json
  step? : Option Nat
  callee? : Option ExpansionTarget

def stepUse (plan? : Option ControlPlan) (j : Nat) (row : Json)
    (callee? : Option ExpansionTarget := none) : StepUse :=
  ⟨row,plan?.bind fun p => p.sites[j]!.map Prod.fst,callee?⟩

structure TemplateSchema where
  data : Json
  types : List String := []
  header? : Option String := none
  plan? : Option ControlPlan := none

def headerFields (h : Logical.Header) (types : TypeNames) (labels : SignatureNames) :
    Except String (String × List (String × Json) × List String) := do
  let p := h.declaration.procedure.get!
  let (name,c) ← Callable.ofProcedure h.declaration.header p
  let (types,fixed) := frameBindings c.typeParams c.frame none types (some (labels.owner?.getD "_source",labels.qualified))
  let view := frameSignatureInfo {} name c types labels
  let opens := Std.HashMap.ofList <| h.inputs.filterMap fun q => q.opening?.map (q.label,·)
  let values := h.outputs.filterMap fun q => q.defaultValue?.map fun v => (q.label,toJson (toString v))
  return (name,[("cold",toJson p.cold),("result_defaults",Json.mkObj values)] ++
    view.roles (fun p => reportOpening p.report opens[p.name]?),fixed)

/-- Read the closed contract through the same typed header and role
    projection used for a procedure. Body defaults also belong to the template. -/
private def wholeSchema (f : DeclarationFamily) (sig : Logical.SignatureTemplate) (types : TypeNames) (labels : SignatureNames) :
    Except String TemplateSchema := do
  let (file,line,column) := f.declarationSite
  let token := (Site.atPosition line column).token
  let ts := #[token "signature", token "Worker"] ++ sig.tokens ++ #[token "<eof>"]
  let h ← Logical.readSignature file ts (sig.bind {nominals := labels.visible}) (some {name? := fun _ name => some name})
  let p := h.declaration.procedure.get!
  let (_,fields,fixed) ← headerFields h types labels
  let header := if p.frame.logical.isNone || sig.tokens.any (·.text == "?") then "proc" else "fn"
  let data := Json.mkObj <| [("kind",Json.str "signature"),("header",toJson header),
    ("public",toJson f.exported),("requires_body",.bool false)] ++ fields
  let params := h.headers.defaults.parameters
  let slots := frameTypes p.frame true
  let reached := if params.isEmpty then slots else (typeRoots slots).filter (!params.contains ·)
  return {data, types := fixed ++ reached, header? := some header}

/-- Locate the source of a static iteration before substituting its operators. -/
def iterationSeparator? (ts : Array Token) (bound : String → Bool) : Option Nat := do
  guard (ts.size > 4)
  let open_ := fun (t : Token) => t.text.contains '{' || bound t.text
  guard (ts[0]!.text == "static" || open_ ts[0]!)
  let op := ts[1]!.text
  guard (op == "for" || op == "expand" || open_ ts[1]!)
  Frame.Family.loopSeparator? ts 2 open_

/-- Read the continued source of a statement iteration. A control plan
    keeps separate statements whenever a shorter selector is possible. -/
def columnHeader (file : String) (first : Nat) (body : Array String) (i : Nat)
    (bound : String → Bool := fun _ => false) (control := false) : Nat × Except String (Array Token) := Id.run do
  let read := fun j =>
    let (stop,raw) := Frame.selectorInput file first body j
    (stop,raw.map Frame.rowTemplate)
  let initial := read i
  let .ok head := initial.2 | return initial
  let open_ := fun (t : Token) => t.text.contains '{' || bound t.text
  let mut stop := initial.1
  let mut ts := head
  for _ in [i:body.size] do
    -- The ordinary grouped reader has already consumed all the rows.
    if ts[ts.size-2]!.text == "]" then return (stop,.ok ts)
    unless ts[0]!.text == "static" || open_ ts[0]! do return initial
    let mut supplied := false
    if ts.size > 2 then
      let op := ts[1]!
      unless op.text == "for" || op.text == "expand" || open_ op do return initial
      if let some k := iterationSeparator? ts bound then
        if k+2 < ts.size then
          if ts[k]!.text == "in" then return (stop,.ok ts)
          supplied := true
    -- In `for left {name} in`, {name} can itself supply the
    -- separator. The next row can then be an independent command.
    if control && ts.size > 5 && (Frame.Family.loopSeparator? ts.pop.pop 2 open_).isSome then
      return (stop,.ok ts)
    let next := Frame.FamilyBody.next body Frame.FamilyBody.content stop
    if next == body.size then return (stop,.ok ts)
    let (last,.ok more) := read next | return initial
    if supplied then
      -- A tuple field can also supply the separator. Prefer an
      -- explicit continuation over treating the last field as a table.
      let word := more[0]!
      unless word.text == "in" || word.text == "[" ||
          (open_ word && (more.size == 2 || more[1]!.text == "[" || open_ more[1]!)) do
        return (stop,.ok ts)
    stop := last
    if more.size ≤ 1 then continue
    -- Continue the logical head without making its words adjacent.
    -- Keep all original sites so each cell still names its supplier.
    let t := ts[ts.size-2]!
    ts := (ts.pop.pop.push {t with continuation? := some (more[0]!.line,0)}) ++ more
  return initial

def controlHeader (f : Frame.DeclarationFamily) (i : Nat) (bound : String → Bool) :=
  columnHeader f.file f.firstLine f.body i bound (control := true)

def literalIteration? (ts : Array Token) (bound : String → Bool) : Option Nat := do
  guard (ts[ts.size-2]?.any (·.text == "]"))
  let i := (← iterationSeparator? ts bound) + 1
  guard (ts[i]?.any (·.text == "["))
  return i

/-- Keep the supplied spellings while dropping a multiline list's optional
    final separator. A single-line trailing comma is an error. -/
def selectorTokens (written ts : Array Token) (bound : String → Bool) : Array Token := Id.run do
  let comma := written.size-3
  unless written[comma]?.any (·.text == ",") do return written
  let some i := literalIteration? ts bound | return written
  let item := ts[i+1]!
  let multiline := item.line > ts[i]!.line && item.text != ","
  let close := Pass.finish (Family.separator multiline) {path := "",tokens := written,pos := comma}
  return if close.toOption.any (!·.1) then written.eraseIdx! comma else written

/-- An adjacent type application can contain names supplied by a row. -/
def templateApplication? (ts : Array Token) (i : Nat) : Option Nat := do
  guard (i > 0 && Parser.applicationStart ts[i-1]! ts[i]!)
  Parser.angleEnd ts (i+1) 1 <|> Parser.angleEnd
    (ts.map fun t => if t.text.contains '{' then t.toSite.token "T" else t) (i+1) 1

/-- Keep adjacency at call and type heads. Reflow inside grouping
    delimiters or at a comma does not change a control row. -/
private def controlText (assembly : Bool) (s : Cursor) :=
  if assembly then DeclarationFamily.tokenText s (s.tokens.size-1) else
  DeclarationFamily.tokenSpan s (s.tokens.size-1) "" fun text t gap =>
    let space := (gap || text.back == ',') && !(text.back matches '(' | '[') && !(t.text matches ")" | "]" | ",")
    (if space then text.push ' ' else text) ++ t.text

/-- An argument can supply either half of a refusal handler. An unresolved
    pair after an expression can be a handler. Primitive operands alone
    (as in `ctz index bits`) do not establish that boundary. -/
def possibleRecovery? (ts : Array Token) (input : Nat → Bool) : Option Nat :=
  let assigned := ts[1]?.any (Logical.Layout.Line.destination ·.text)
  let start := if assigned then 3 else 1
  if start+2 >= ts.size then none else
  -- A field, index, update operator or using prefix can put the
  -- assignment farther into the row. The handler still follows a value.
  let expression := assigned || ts[0]!.text == "guard" ||
    ts.any (fun t => t.text == "=" || t.text == ":=") 2
  Logical.Layout.Line.firstIndex? ts (fun i t =>
    let prev := ts[i-1]!.text
    let complete := prev == ")" || expression && (prev.back == '}' || Logical.Conditional.followsValue ts i)
    (t.text == "or" || complete && input i) &&
      ts[i+1]?.any (fun n => Logical.Layout.Line.exitWord n.text || n.text != t.text && input (i+1)) &&
      !Logical.Layout.Line.inBindings ts i) start

/-- A block runs at the splice in this ordered set of source scopes.
    Keep guards, transfers, handlers and writes to fragment inputs. -/
def blockSteps? (f : DeclarationFamily) (nested := false) : Option ControlPlan :=
  if !(f.statements && (nested || f.body.any Collection.bodyMarker)) then none else some <| Id.run do
    let key := fun x => Source.labelName (Family.unbraced x)
    let inputs : Std.HashMap String TemplateInput :=
      f.parameters.foldl (fun m p => m.insert (key p.key) p.input) {}
    let textInputs := f.parameters.any (fun p => !p.input.captured)
    let textual := fun text => textInputs && (inputs[key text]? matches some .text)
    let locals := Std.HashSet.ofArray (f.locals.keys.map key)
    let supplied := fun text =>
      let name := key text
      inputs.contains name || locals.contains name || text.contains '{' ||
        f.locals.selected?.any (fun (h : Frame.FragmentHeads) => h.commands.contains text)
    let mut unused := locals
    let mut rows := []
    let mut stop := 0
    for j in [:f.body.size] do
      if j < stop then continue
      let raw := f.body[j]!
      unless FamilyBody.content raw do continue
      let iteration := !f.assembly && (FamilyDirective.keyword? raw.toSubstring.trimLeft matches some "for" | some "expand")
      let (next,words) := if iteration then controlHeader f j supplied else f.selector j
      stop := next
      if let .ok tokens := words then rows := (j,next,tokens) :: rows
    let mut shown := []
    let mut reads := []
    for (j,next,tokens) in rows do
      let raw := f.body[j]!
      let pad := FamilyBody.padding raw
      let terms := Frame.rowTemplate tokens
      let head := terms[0]!.text
      let body := Collection.bodyMarker raw
      -- A call can edit its receiver or a place even if its result
      -- goes unused. A syntax input can itself be a refusing call.
      if unused.contains (key head) && terms[1]?.any (·.text == ":=") &&
          !tokens.any (fun t => (t.text matches "?" | "or" | "fn" | "spawn" | "=>") ||
            textual t.text) then
        let invokes := fun k (t : Token) =>
          t.text == "(" && (Logical.Conditional.followsValue terms k || terms[k-1]!.text.back == '}') ||
          t.text == "<" && (templateApplication? terms k).any (fun j => terms[j]!.text == "(")
        let i := FamilyBody.nextStart f.body FamilyBody.content next
        unless f.body[i]?.any (fun s => FamilyBody.padding s > pad) ||
          terms.any (·.text == "(") && (Logical.Layout.Line.firstIndex? terms invokes 3).isSome ||
          (possibleRecovery? terms (fun k => supplied terms[k]!.text)).isSome do continue
      for h : k in [:terms.size] do
        if unused.isEmpty then break
        let t := terms[k]
        -- A bare .. argument reads places by name. Fragment syntax
        -- can supply that argument even without a written range.
        let forwarded := (t.text == ".." || textual t.text) &&
          (terms[k+1]?.any (fun n => n.text matches "," | ")" | "<eof>") || operandLabelAt terms (k+1)) &&
          (head != "static" || supplied head)
        unused := if forwarded then {} else unused.erase (key t.text)
      let fixed? := if head != "expand" then none else
        (Pass.finish reference {path:=f.file,tokens,pos:=1}).toOption.filter fun (t,_) =>
          !inputs.contains (key t.text) && !t.text.contains '{'
      let action := match fixed? with
        | some (_,rest) => ("expand",controlText f.assembly rest)
        | none =>
          let tokens := if f.assembly then tokens else selectorTokens tokens terms supplied
          ("form",if body then "..body" else controlText f.assembly {path:=f.file,tokens})
      shown := (j,pad,action,tokens) :: shown
      if !body && head != "expand" && (tokens.any (fun t => t.text matches "::" | ".") ||
          action.2.contains '<' && action.2.contains '>') then reads := (j,action.2) :: reads
    let mut steps : Array Json := #[]
    let mut sites := Array.replicate f.body.size none
    let mut parents : List (Nat × Nat) := []
    for (j,pad,action,tokens) in shown do
      parents := parents.dropWhile (fun p => p.1 >= pad)
      let step := Json.mkObj ([(action.1,.str action.2)] ++ Json.opt "parent" (parents.head?.map Prod.snd))
      sites := sites.set! j (some (steps.size,tokens))
      parents := (pad,steps.size) :: parents
      steps := steps.push step
    return {steps,sites,reads}

def templateSchema (f : DeclarationFamily) (types : Thunk TypeNames := .pure {}) (spell : String → String := id)
    (defining : TypeBindings := {}) (labels : SignatureNames := {}) : Except String TemplateSchema := do
  if let some (.whole sig) := f.signature? then return ← wholeSchema f sig types.get labels
  if let some (.inputs inputs vars) := f.signature? then
    unless vars.isEmpty do
      let name := {vars[0]! with role := .signatureInput 0, text := "group"}
      let sig := {tokens := vars ++ Logical.captured name, bound := #[inputs]}
      return ← wholeSchema f sig types.get labels
  let (kind,params) := match f.inputs? with
    | some inputs => ("signature",groupParameters inputs types.get spell)
    | none =>
      let captures := templateCaptures f defining types
      let params := f.parameters.map fun p => templateParameter spell p captures[p.key]?
      (if f.statements then "fragment" else "family",params)
  let block? := blockSteps? f
  let data := Json.mkObj <| [
    ("kind",.str kind), ("public",toJson f.exported), ("parameters",.arr params),
    ("requires_body",toJson block?.isSome)] ++ Json.opt "control" (block?.map (·.steps))
  return {data,plan? := block?, types := f.inputs?.elim [] fun ps => ps.val.map (·.ty)}

/-- The source of an imported name may differ from its defining file. -/
structure TemplateInfo where
  name : String
  family : DeclarationFamily
  types : Thunk TypeNames
  defining : TypeBindings := {}
  scope : String
  imported? : Option String := none
  labels : SignatureNames := {}

def importTarget (moduleName name : String) :=
  Identifier.short moduleName ++ "." ++ Identifier.short name

def TemplateInfo.report (row : TemplateInfo) : Except String Json := do
  let f := row.family
  let (file,line,column) := f.declarationSite
  let target := spellPlace (row.imported?.elim row.name fun m => importTarget m row.name)
  let schema ← templateSchema f row.types logicalType row.defining row.labels
  let (form,call) := match schema.header?, f.inputs? with
    | some kind,_ => ("header",kind ++ " worker:" ++ target)
    | _,some _ => ("splice",Logical.publicKey target)
    | _,_ =>
      let form := if f.statements then "expand" else "instantiate"
      let args := (f.parameters.toList.takeWhile (!DeclarationFamily.optional ·)).map (Family.unbraced ·.key)
      (form,form ++ " " ++ target ++ "(" ++ ", ".intercalate args ++ ")")
  let imports := row.imported?.toList.map fun m => Json.mkObj [("form","import"),("text",toJson ("import " ++ m))]
  let calls := imports.toArray.push (Json.mkObj [("form",form),("text",call)])
  let calls := if schema.header?.isSome && f.inputs?.isSome then
    calls.push (Json.mkObj [("form","splice"),("text",toJson (Logical.publicKey target))]) else calls
  return schema.data.mergeObj <| Json.mkObj [
    ("name",row.name), ("scope",row.scope),
    ("declaration",Json.mkObj [("file",file),("line",toJson line),("column",toJson column)]),
    ("calls",.arr calls)]

def withTemplates (report : Json) (forms : List TemplateInfo) : Except String Json := do
  if forms.isEmpty then return report
  let ordered := forms.mergeSort (·.name ≤ ·.name)
  return report.setObjVal! "templates" (.arr (← ordered.toArray.mapM TemplateInfo.report))

end Vive.Surface.Driver
