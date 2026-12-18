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
  let expr := call target args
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
  spell : String → String := id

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
    (name,labels.spell (if c.logical then logicalType ty else ty))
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
      let render := labels.spell ∘ exitText paths owner
      ⟨c.frame.entry.map (labels.spell ∘ entryText paths owner (!c.logical)),ok.map render,err.map render⟩) }

private def templateParameter (roles : OperandRoles) (spell : String → String) (labels : Thunk (Std.HashSet String))
    (f : TemplateFormal) (bound? : Option String) : Json :=
  let (mode,ty) := match f.input with
    | .text =>
      let role := if roles.fragments.contains f.key then "fragment"
        else if roles.catalogs.contains f.key then "catalog"
        else if roles.fields.contains f.key then "field" else "syntax"
      (role,none)
    | .capture .place => ("place",none)
    | .capture .constant => ("static",none)
    | .capture (.value ty) => ("value",bound? <|> ty.map Subtype.val)
  let default? := if f.input.captured then f.default? else bound?.map spell <|> f.default?
  let spelling? := if default? == f.default? || !labels.get.contains f.key then none else
    (f.default?.map Source.labelPath).filter (some · != default?)
  Json.mkObj <| [("name",.str f.key),("mode",.str mode)] ++ Json.opt "type" (ty.map spell) ++
    Json.opt "default" default? ++ Json.opt "spelling" spelling?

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

export Frame (typeRoots)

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

/-- The parameter reader checks that role keys are unique. Positions delimit defaults. -/
private abbrev InputIndex := Std.HashMap String (TemplateFormal × Nat)

/-- Private operand names persist in syntax defaults. A protected static
    name also denotes the lexical type in an annotation. Counts are separate. -/
private def templateRoot (inputs : Thunk InputIndex) (p : TemplateFormal) (n : String) : String := Id.run do
  if n.front != '{' then return n
  let root := Text.before n '.'
  let key := Family.roleKey root
  let some (q,i) := inputs.get[key]? | return n
  let lexical := match q.input with
    | .capture .constant => (Family.unbraced q.key).front == '`'
    | .capture _ => !p.input.captured
    | .text => false
  unless lexical && (p.input.captured || i < inputs.get[Family.roleKey p.key]!.2) do return n
  return key ++ n.drop root.length

/-- A folded name belongs to the selection that formed it. Keep the
    formula for other readers, including type arguments and place names. -/
private def catalogLabels (terms : Array Token) (labels : TypeBindings) :=
  if labels.isEmpty then terms else terms.map fun t =>
    match labels[t.text]? with
    | some text => {t with text, role := .rowPlace t.toSite}
    | none => t

/-- Defer a selector with an unknown supplier or member. Literal
    references on either side still belong to the defining scope. -/
private def openOperands? (codes : Codes) (terms : Array Token)
    (reader := CodeColumns.readCell .count codes) (spell : String → String := id)
    (inputs : Substitution.Bindings := {}) (places : Std.HashSet String := {})
    (labels : TypeBindings := {}) : Option (Array Token) := do
  let ts := catalogLabels terms labels
  let mut out := Array.mkEmpty ts.size
  let mut next := 0
  for token in ts, i in [:ts.size] do
    if i < next then continue
    let codes := codes.atSite token.toSite
    let some ref := Codes.codeAt? token.operandName.text ts i codes | out := out.push terms[i]!; continue
    let stop := i+1+ref.extra
    next := stop
    -- A supplied receiver cannot borrow column names from a hidden namesake.
    if !(token.role matches .rowPlace _) && inputs.contains (slotName token.text) then
      out := out ++ terms.extract i stop
      continue
    -- A column hole or a computed suffix can extend a recognized prefix.
    let field := ref.read == .ordinal && ts[stop]?.any (·.text == ".")
    let last := if field then stop+1 else stop-1
    let pending := (Logical.CodeScope.Formula.head? ts last).isSome ||
      field && ts[last]?.any (·.text.contains '{') && !ts[last+1]?.any (·.text == "(")
    if pending || ts.any (·.text.contains '{') i stop then
      let mut selector := ts.extract i stop
      if let some catalog := codes.group? ref.family then
        if let some j := selector.findIdx? (·.text == "::") then
          selector := #[{token with text := spell catalog.family}] ++ selector.extract j selector.size
      out := out ++ selector
    else if ref.member == "[" then
      let close ← elementEnd? ts stop ["]"]
      -- Each member of a subset selects from the same catalog. A supplied
      -- label keeps its issuer without obscuring the fixed ordinals.
      let group ← codes.group? ref.family
      out := out.push {token with text := "["}
      for t in ts[stop:close] do
        if t.text == "," then
          out := out.push t
          continue
        let key := slotName t.text
        if (!(t.role matches .rowPlace _) && inputs.contains key) || (t.text.contains '{' && !places.contains key) then
          let member := if t.text.contains '{' then t.text else "{" ++ key ++ "}"
          out := out.push {t with text := spell group.family ++ "::" ++ member}
        else
          let n ← (group.value ref.family (Source.labelName key)).toOption
          out := out.push {t with text := toString n}
      next := close
    else if ref.member == "*" && ref.read == .ordinal then
      out := out ++ (← codes.group? ref.family).membership token.toSite
    else out ← (codes.expand out token ref.family ref.member ref.read (some reader)).toOption
  return out

/-- Keep a computed name together in the declaration. The original
    formula stays visible when it depends on an overridable input. -/
private def formulaTerms (chars : Array Char) (ts : Array Token)
    (codes? : Option Codes) (inputs : Substitution.Bindings := {}) (spell : String → String := id) :
    Array Token × TypeBindings := Id.run do
  let mut labels : TypeBindings := {}
  let mut out := #[]
  let mut next := 0
  for i in [:ts.size] do
    if i < next then continue
    unless Logical.CodeScope.Formula.opener ts (i+1) && Template.adjacent ts i &&
        Template.namePart (Identifier.valid ·) ts[i]! do continue
    let stop := Logical.Calls.through ts.size (fun j => ts[j]!.text != "}") (i+2)
    if stop == ts.size then break
    let token := ts[i]!
    let mut tail := ts.extract (i+2) stop
    if let some codes := codes? then
      if tail.any (·.text == "::") then
        tail := (openOperands? codes tail (spell := spell) (inputs := inputs)).getD tail
    let body := String.join <| (tail.push ts[stop]!).toList.map fun t =>
      if chars[t.column-2]?.any Char.isWhitespace then " " ++ t.text else t.text
    let text := token.text ++ "{" ++ body
    if let some codes := codes? then
      unless tail.any (fun t => inputs.contains (slotName t.text)) do
        if let .ok (.join label _) := Logical.CodeScope.Formula.splice codes ts i then
          labels := labels.insert text label
    out := (out ++ ts.extract next i).push ({token with text}.through ts[stop]!)
    next := stop+1
  return (if next == 0 then ts else out ++ ts.extract next ts.size,labels)

/-- An open count may still contain literal catalog references. Keep
    its operators and input names when a complete width is unavailable. -/
private def templateCount? (defaults : StaticWord.Scope) (ts : Array Token) (interval := false) : Option String := do
  let symbolic := ts.any (·.text.contains '{')
  guard (!symbolic || ts.any (·.text.contains ':'))
  let codes ← defaults.codes.get.toOption
  let ts := if symbolic then rowTemplate ts else ts
  let formulas := symbolic && Logical.CodeScope.Formula.present ts
  let ts := if !formulas then ts else
    let (words,labels) := formulaTerms #[] ts (some codes)
    catalogLabels words labels
  if interval || symbolic && (!formulas || ts.any (·.text.contains '{')) then
    let words ← openOperands? codes ts
    return String.join (words.toList.map Token.text)
  (Dimension.required codes ts).toOption

/-- Resolve array counts and range bounds without changing the defaults of any
    inputs it references. A supplied operand keeps its own type. -/
private def templateBounds? (defaults : StaticWord.Scope) (ty : String) : Option String := do
  guard (ty.contains ',')
  let ts ← (lex "" ty 1).toOption
  let interval := ts.any (·.text == "range")
  guard (interval || ts.any (fun t => Logical.Rows.arrayHead t.text))
  let mut counts : TypeNames := {}
  for dim in Dimension.uses ts false do
    let terms := ts.extract dim.first dim.stop
    if let some n := templateCount? defaults terms then
      counts := counts.insert (Dimension.key terms) n
  let ty := counts.resolve ty
  if interval && ty.contains ':' then
    let bounds ← (lex "" ty 1).toOption
    return (templateCount? defaults bounds.pop true).getD ty
  return ty

private def syntaxInput (p : TemplateFormal) := p.input matches .text | .capture .constant

private def templateSlot (key : String) := "{" ++ Family.unbraced key ++ "}"

/-- A growing intermediate piece can only contribute to an actual
    name in the defining vocabulary. Keep impossible joins symbolic. -/
private def nominalExtent (owner : TypeNames) := Core.deferredIndex fun _ =>
  owner.bindings.fold (init := 0) fun size name _ => max size name.utf8ByteSize

private def computedName (name : String) :=
  name.contains '{' && name.contains '(' && (name.splitOn "{(").length > 1

private def nameHole (test : String → Bool) (p : TemplateFormal) :=
  p.default?.any test || match p.input with
  | .capture (.value (some ty)) => test ty.val
  | _ => false

/-- Collect earlier inputs of a digit calculation only if a public name uses it.
    An annotation can refer to a later input. A default sees only preceding ones. -/
private def digitInputs (f : DeclarationFamily) : Std.HashSet String := Id.run do
  let read := fun (used : Std.HashSet String) (s : String) =>
    ((lex f.file s 1).toOption.getD #[]).foldl (fun u t => u.insert (Family.roleKey t.text)) used
  let mut names : Std.HashSet String := {}
  let mut terms : Std.HashSet String := {}
  for p in f.parameters do
    if let .capture (.value (some ty)) := p.input then
      if computedName ty.val then terms := read terms ty.val
      else if ty.val.contains '{' then names := read names ty.val
  for p in f.parameters.toList.reverse do
    let some raw := p.default? | continue
    let key := Family.roleKey p.key
    let selected := names.contains key
    if computedName raw || terms.contains key || (selected && p.input.captured) then
      terms := read (terms.insert key) raw
    else if selected || raw.contains '{' then names := read names raw
  return terms

private def digitCell? (s : String) : Option String :=
  (number.value? s).map toString <|> (primitiveCell? s).map (fun _ => s)

private def bindDefaultName (extent : Thunk Nat) (f : DeclarationFamily) (scalar? : String → Option StaticWord.Scope)
    (closed? : Option String) (names : Substitution.Bindings) (p : TemplateFormal) :=
  let value? : Option String := do
    let raw ← p.default?
    if p.input.captured then
      -- Preserve width in expressions. Name interpolation extracts the digits.
      if let some cell := digitCell? (closed?.getD raw) then return cell
      let scope ← scalar? p.key
      let term := Substitution.text raw names
      guard (!term.contains '{')
      if let some cell := digitCell? term then return cell
      let ts ← (lex f.file term 1).toOption
      let read := fun mode => (StaticWord.named mode f.file ts.pop ts[0]!.toSite).toOption
      -- A checked call can use restricted arithmetic. A wrapping caller
      -- can select the name even when checked arithmetic would refuse.
      let n ← read scope <|> if f.statements && !f.assembly then read {scope with wrapping := true} else none
      return n.spelling {scope with lexical? := none}
    if (raw.back == ')' || raw.contains ':') && (scalar? p.key).isSome then
      return Substitution.text raw names
    if raw.contains '{' || raw.contains '.' then
      let value := Substitution.text raw names
      guard (value.utf8ByteSize ≤ raw.utf8ByteSize ||
        (Source.labelPath (Substitution.spelling true value)).utf8ByteSize ≤ extent.get || (scalar? p.key).isSome)
      return value
    return (names[slotName raw]?).getD (Source.labelName raw)
  names.insert p.key (value?.getD (templateSlot p.key))

/-- An interpolated type name can have a lexical default. Follow declared
    name inputs only. Required inputs and the selection itself stay open. -/
private def defaultPath? (owner : TypeNames) (names : Substitution.Bindings)
    (defaults? : Option StaticWord.Scope) (name : String) : Option String := do
  let formula := computedName name
  guard (formula || !names.isEmpty && (name.contains '.' || name.contains '{' && !names.contains (slotName name)))
  let path := Substitution.scan name names 0 0 ⟨"",{number := 0}⟩
  guard (formula || !path.origin.changes.isEmpty)
  let text ← if !computedName path.text then some path.text else do
    let ts ← (lex "" path.text 1).toOption
    let codes ← (defaults?.getD {}).codes.get.toOption
    let joined ← (Logical.CodeScope.resolve "" codes ts).toOption
    pure (String.join (joined.pop.toList.map Token.text))
  owner.nominal? (Source.labelPath text)

/-- Literal annotations belong to the definition. An annotation sees all
    syntax and static inputs. A default sees only earlier ones. -/
private def templateCaptures (f : DeclarationFamily) (scope : Source.FileExports) (types : Thunk TypeNames)
    (defaults? : Option StaticWord.Scope) (roles : OperandRoles) (references : List String)
    (names? : Option Substitution.Bindings) : TypeBindings × List String := Id.run do
  let defining := scope.nominals
  let mut bound : TypeBindings := {}
  let (operands,linked) := references.partition (·.front == '{')
  let mut fixed := linked
  let mut used := Std.HashSet.ofList operands
  let mut roles := roles
  let named := !(roles.fields.isEmpty && roles.fragments.isEmpty && roles.catalogs.isEmpty)
  let typed := !used.isEmpty || f.parameters.any (·.input matches .capture (.value (some _)))
  unless named || typed && (!defining.isEmpty || defaults?.isSome) do
    return (bound,Analysis.unique fixed)
  let (vars,captures) := f.parameters.toList.partition syntaxInput
  let slot := templateSlot ∘ TemplateFormal.key
  let mut slots : Substitution.Bindings := .ofList (vars.map fun p => (p.key,slot p))
  let mut names := names?.getD (vars.foldl (bindDefaultName (nominalExtent defining) f (fun _ => none) none) {})
  let owner : TypeNames := defining
  let inputs : Thunk InputIndex := Core.deferredIndex fun _ =>
    .ofList (f.parameters.toList.zipIdx.map fun entry => (Family.roleKey entry.1.key,entry))
  for p in captures ++ vars.reverse do
    let raw ← match p.input with
      | .capture (.value (some ty)) => pure ty.val
      | .capture .constant | .text =>
        slots := slots.erase p.key
        names := names.erase p.key
        if p.input.captured then continue
        let some raw := p.default? | continue
        if named then
          let key := slotName raw
          if slots.contains key then
            -- A whole input forwards its declaration role to the earlier default.
            let follow := fun (set : Std.HashSet String) => if set.contains p.key then set.insert key else set
            roles := {roles with
              fields := follow roles.fields, fragments := follow roles.fragments, catalogs := follow roles.catalogs}
          else
            let name := Source.labelPath raw
            let supplied := slots.contains (slotName (Text.before name '.'))
            if roles.fields.contains p.key then
              if let some (layout,field) := Identifier.qualified name then
                if let some prior := slots[slotName layout]? then used := used.insert prior
                else if let some key := defaultPath? owner names defaults? layout then fixed := key :: fixed
                else if !supplied then
                  if let some key := defining[Source.memberName layout]? then
                    bound := bound.insert p.key (types.get.getD key key ++ "." ++ field)
                    fixed := key :: fixed
            else if !supplied then
              let target? := if roles.fragments.contains p.key then scope.templates[name]?
                else if roles.catalogs.contains p.key then scope.codes[name]? else none
              if let some key := target? then bound := bound.insert p.key key
        unless used.contains (slot p) do continue
        pure raw
      | .capture _ => continue
    -- Inputs.annotation treats a single identifier as a type unless it
    -- names a syntax input. Static inputs substitute inside compound types.
    let atom := Identifier.valid raw
    if atom then
      if let some input := slots[raw]? then
        let literal := p.input.captured && defining.contains raw && inputs.get[raw]!.1.input.captured
        unless literal do
          used := used.insert input
          continue
    let ty := if atom then raw else TypeNames.expandNotation (if slots.isEmpty then raw else Substitution.text raw slots)
    let rename := fun n token =>
      match owner.nominal? (templateRoot inputs p n) with
      | none => token
      | some symbol =>
        let name := types.get.getD symbol symbol
        let root := Text.before name '.'
        if slots.contains root then "`" ++ root ++ "`" ++ name.drop root.length else name
    let bounds? := defaults?.bind (templateBounds? · ty)
    let shown := if atom then rename ty ty else TypeNames.mapConstructors rename (bounds?.getD ty)
    -- Keep the issuer before selecting a shorter name for display.
    let roots := if atom then [ty] else typeRoots [ty]
    let declared := roots.filterMap fun n => owner.nominal? (templateRoot inputs p n) <|> defaultPath? owner names defaults? n
    if bounds?.isSome || shown != ty || !declared.isEmpty then bound := bound.insert p.key shown
    fixed := declared ++ fixed
    used := used.insertMany roots
  return (bound,Analysis.unique fixed)

structure TemplateSchema where
  data : Json
  types : List String := []
  header? : Option String := none

private def completeSignature? (f : DeclarationFamily) : Option Logical.SignatureTemplate := do
  match ← f.signature? with
  | .whole sig => return sig
  | .inputs inputs vars =>
    let first ← vars[0]?
    let name := {first with role := .signatureInput 0, text := "group"}
    return {tokens := vars ++ Logical.captured name, bound := #[inputs]}

private structure SignatureHeader where
  header : Logical.Header
  name : String
  worker : Callable
  spellings : TypeNames
  roots : List String

/-- Distinguish bound parameters from fixed types captured in a borrowed input. -/
private def readHeader (f : DeclarationFamily) (sig : Logical.SignatureTemplate) (types : TypeNames)
    (labels : SignatureNames) : Except String SignatureHeader := do
  let (file,line,column) := f.declarationSite
  let token := (Site.atPosition line column).token
  let ts := #[token "signature", token "Worker"] ++ sig.tokens ++ #[token "<eof>"]
  let h ← Logical.readSignature file ts (sig.bind {nominals := labels.visible}) (some {name? := fun _ name => some name})
  let p := h.declaration.procedure.get!
  let (name,c) ← Callable.ofProcedure h.declaration.header p
  let (spellings,fixed) := frameBindings c.typeParams c.frame none types (some (labels.owner?.getD "_source",labels.qualified))
  let params := h.headers.defaults.parameters
  let slots := frameTypes p.frame true
  let reached := if params.isEmpty then slots else (typeRoots slots).filter (!params.contains ·)
  return ⟨h,name,c,spellings,fixed ++ reached⟩

private def wholeSchema (f : DeclarationFamily) (sig : Logical.SignatureTemplate) (types : TypeNames) (labels : SignatureNames) :
    Except String TemplateSchema := do
  let ⟨h,name,c,spellings,roots⟩ ← readHeader f sig types labels
  let p := h.declaration.procedure.get!
  let view := frameSignatureInfo {} name c spellings labels
  let opens := Std.HashMap.ofList <| h.inputs.filterMap fun q => q.opening?.map (q.label,·)
  let values := h.outputs.filterMap fun q => q.defaultValue?.map fun v => (q.label,toJson (toString v))
  let header := if p.frame.logical.isNone || sig.tokens.any (·.text == "?") then "proc" else "fn"
  let data := Json.mkObj <| [("kind",Json.str "signature"),("header",toJson header),
    ("public",toJson f.exported),("requires_body",.bool false),
    ("cold",toJson p.cold),("result_defaults",Json.mkObj values)] ++
    view.roles (fun p => reportOpening p.report opens[p.name]?)
  return {data, types := roots, header? := some header}

private def templateEffect : TemplateEffect → Json
  | .exit keyword => Json.mkObj [("exit",.str keyword)]
  | .loop action => Json.mkObj [("loop",.str action)]
  | .label name defines => Json.mkObj [("label",.str name),("use",.str (if defines then "define" else "goto"))]
  | .yield refusal => Json.mkObj [("yield",.str (if refusal then "fail" else "value"))]
  | .block effect => Json.mkObj [("block",templateEffect effect)]
  | .body worker loop retry edit value =>
    let contexts := [("worker",worker),("loop",loop),("retry",retry),("edit",edit),("value",value)]
    Json.mkObj [("body",toJson ((contexts.filter Prod.snd).map Prod.fst))]

/-- Resolve a constructor or scalar member at the token that selects it.
    An earlier place shadows a dotted field, but cannot supply a type. -/
private def defaultType? (owner : TypeNames) (display : String → String) (defaults? : Option StaticWord.Scope)
    (earlier : Substitution.Bindings) (places : Std.HashSet String) (ts operands angles : Array Token) (i : Nat) :
    Option (Nat × String × List String) := do
  guard (ts[i+1]?.any fun t => t.text matches "(" | "<" | ".")
  let t := ts[i]!
  guard (i == 0 || !(ts[i-1]!.text matches "." | "::"))
  let key := slotName t.text
  let mut name := (if earlier.contains key then t else operands[i]!).unquoted.text
  let mut lexical? := none
  let mut j := i+1
  if ts[j]?.any (·.text == ".") then
    let member ← ts[j+1]?
    let full := name ++ "." ++ member.unquoted.text
    if ts[j+2]?.any (fun next => next.text matches "." | "<" | "(") then
      lexical? := defaultPath? owner earlier defaults? (t.text ++ "." ++ member.text)
    if lexical?.isSome || (owner.nominal? full).isSome || ts[j+2]?.any (·.text == "<") then
      name := full
      j := j+2
  if j == i+1 && t.text.contains '{' then lexical? := defaultPath? owner earlier defaults? t.text
  let stop := (Parser.applicationEnd angles j ts[j-1]! (← ts[j]?)).getD j
  let op := (← ts[stop]?).text
  let member := if op == "." then ts[stop+1]?.elim "" Token.text else ""
  let selected := member.contains '{'
  let call := op == "(" || ((selected || member == "from_bits") && ts[stop+2]?.any (·.text == "("))
  guard (call || selected || (NumericMember.named? (Source.memberName member)).isSome)
  guard (stop > j || lexical?.isSome || (owner.nominal? name).isSome || earlier.contains key)
  let ty := if stop == j then name else
    let args := String.join ((ts.extract j stop).toList.map Token.text)
    -- An escaped input keeps its binding when type notation drops quotes.
    let args := if earlier.isEmpty || !args.contains '`' then args else
      let quoted := (ts.extract j stop).foldl (init := ({} : Substitution.Bindings)) fun env t =>
        if t.text.front == '`' && earlier.contains t.text then env.insert t.text (templateSlot t.text) else env
      Substitution.text args quoted
    TypeNames.expandNotation (name ++ args)
  let mut found : TypeNames := {}
  let mut roots := []
  for n in typeRoots [ty] do
    let input := if n == name then key else slotName (Text.before n '.')
    if !call && stop == j && places.contains input then continue
    let supplied? := if n == name then lexical? else defaultPath? owner earlier defaults? n
    if let some key := supplied? then
      roots := key :: roots
      continue
    if earlier.contains input then
      roots := templateSlot input :: roots
      continue
    let some symbol := owner.nominal? n | continue
    found := found.insert n (display symbol)
    roots := symbol :: roots
  guard (!roots.isEmpty)
  if found.isEmpty then return (i+1,t.text,roots)
  return (stop,found.resolve ty,roots)

private structure CatalogDefault where
  next : Nat
  text : String
  bits : Array (Nat × Nat) := #[]
  supplier? : Option String := none

private def catalogArgs? (ts : Array Token) (i : Nat) : Option (Nat × Array (Array Token)) := do
  guard (ts[i+1]?.any (·.text == "(") && (i == 0 || !(ts[i-1]!.text matches "." | "::")))
  let stop ← elementEnd? ts (i+2) [")"]
  let tokens := Logical.markedInputs (ts.extract i (stop+1))
  let span : Parse (Array Token) := do
    let c ← get
    DeclarationFamily.valueSpan false
    return c.tokens.extract c.pos (← get).pos
  let (args,_) ← (Pass.finish (Parser.arguments span) {path := "", tokens, pos := 2}).toOption
  return (stop,args)

/-- A byte view's length and a conditional mask produce words. A written
    byte literal's length and an unconditional mask produce integer literals. -/
private def catalogNumbers (scope : StaticWord.Scope) (chars : Array Char) : Expr → Expr
  | .field owner key =>
    if let .ok (some n) := byteLiteralProperty? owner key.text then
      let i := owner.site.column-1
      let quoted := chars[i]? == some '"' || (chars[i]? == some 'b' && chars[i+1]? == some '"')
      if quoted then .literal key n else word key n
    else .field (catalogNumbers scope chars owner) key
  | .unary op x => .unary op (catalogNumbers scope chars x)
  | .binary op x y =>
    Expr.foldInfix (m := Id) (fun _ => true) op x y (fun arg _ => catalogNumbers scope chars arg)
      (fun t _ _ => Expr.binary t)
  | .call t xs => Id.run do
    let args := xs.attach.map fun a => catalogNumbers scope chars a.val
    if t.intrinsic "maskof" then
      let test := fun (i : Fin args.size) => StaticWord.setMember scope "" (StaticWord.callOperand t args[i.val])
      if let .ok (.ofNat bits) := StaticWord.applyMask scope "" t args test then
        if args.any (fun x => (namedArgument? x).isSome) then return word t bits
        return .literal t bits
    return .call t args
  | e => e
decreasing_by
  all_goals first | decreasing_tactic | have := Array.sizeOf_lt_of_mem a.property; simp_wf; omega
where
  word (t : Token) (n : Nat) := ({t with role := .integer "word"} : Token).integerValue (.literal t n)

/-- A fixed catalog index selects the same row in checked and wrapping
    callers. A supplied operand or a possible refusal keeps the index open. -/
private def fixedIndex? (scope : StaticWord.Scope) (input : String → Bool)
    (chars : Array Char) (terms : Array Token) (site : Site) : Option Nat := do
  guard (!terms.any (fun t => input (slotName t.text)))
  let (e,_) ← (StaticWord.parseExpr scope "" (selectOperands terms) site).toOption
  if let .literal _ n := e then return n
  let catalog := terms.any fun t => t.text == "maskof" || Core.ByteLiterals.quoted t.text
  let evaluate := fun mode =>
    let s := {scope with wrapping := mode}
    let e := if catalog then catalogNumbers s chars (StaticWord.selections e) else e
    (StaticWord.setMember s "" e).toOption
  let .ofNat n ← evaluate false | none
  guard ((← evaluate true) == .ofNat n)
  return n

/-- Read fixed selections with the catalog's own spelling and mask readers.
    A mask supplies word context. Keep the operation and each condition. -/
private def defaultQuery? (spell : String → String) (scope : StaticWord.Scope) (earlier : Substitution.Bindings)
    (index? : Array Token → Site → Option Nat) (chars : Array Char) (ts : Array Token) (i : Nat) : Option CatalogDefault := do
  let (stop,args) ← catalogArgs? ts i
  let op := ts[i]!
  guard (op.text == "maskof" || args.size == 2)
  let parse := fun arg => (StaticWord.parseExpr scope "" arg op.toSite).toOption.map Prod.fst
  let receiver ← args[0]?
  let book ← (parse receiver).bind catalogName?
  let input? := fun (key : Token) =>
    if key.role matches .rowPlace _ then none else
    let escaped := chars[key.column-1]?.any fun c => c == '`' || c == '{'
    let name := if escaped then Family.bindingName key.text else key.text
    if earlier.contains name then some name else none
  let supplied := receiver.any fun t =>
    (t.column == book.column || chars[t.column-1]? == some '{') && (input? t).isSome
  if supplied then return {next := i+1, text := op.text, supplier? := input? book}
  let group ← (← scope.codes.get.toOption).groupAt? book
  let keep := fun (generic : Bool) (bits : Array (Nat × Nat)) =>
    let j := i+2+receiver.size
    let text := op.text ++ "(" ++ (if generic then spell group.family ++ "," else "")
    ({next := if ts[j]!.text == "," then j+1 else j, text, bits} : CatalogDefault)
  if op.text == "nameof" then
    if let some n := index? args[1]! op.toSite then
      if let some name := group.spelling? (toString n) then
        return {next := stop+1, text := "\"" ++ name ++ "\""}
    return keep true #[]
  let read := fun key => (CodeMask.value group book key).toOption
  let all ← if args.size == 1 then read none else some 0
  let mut fixed := all
  let mut bits := #[]
  let mut dynamic := false
  let mut generic := false
  for arg in args[1:] do
    -- Read only the label. An open condition need not be an expression yet.
    let test := operandLabelAt arg 0
    let key? := if test then
      (Pass.finish Parser.operandLabel {path := "", tokens := arg}).toOption.map (·.1.1)
      else (parse arg).bind Expr.bareName?
    let literal? := key?.filter fun k => (test && chars[k.column-1]? != some '{') || (input? k).isNone ||
      arg.any (fun t => t.column == k.column && (t.role matches .rowPlace _))
    let some key := literal? |
      generic := true
      continue
    let bit ← read (some key)
    dynamic := dynamic || test
    bits := bits.push (key.column,bit)
    fixed := fixed ||| bit
  if !dynamic && !generic then return {next := stop+1, text := "maskof(" ++ toString fixed ++ ")"}
  return keep generic bits

/-- A spelling or column value can itself supply an index. Resolve
    fixed catalog selections from the innermost operand outwards. -/
private def fixedSelections (scope : StaticWord.Scope) (read : Codes → ColumnReader)
    (index? : Array Token → Site → Option Nat) (query? : Array Token → Nat → Option CatalogDefault)
    (terms : Array Token) : Array Token := Id.run do
  unless terms.any (fun t => t.text == "nameof" || (t.role matches .column _)) do return terms
  let mut out := Array.mkEmpty terms.size
  let mut starts := []
  for t in terms do
    if t.text == "[" || t.text == "(" then starts := out.size :: starts
    out := out.push t
    if t.text == "]" || t.text == ")" then
      if let i :: rest := starts then
        starts := rest
        if let some cell := cell? out i then
          out := (out.shrink (i-1)).push cell
  return out
where
  cell? (ts : Array Token) (i : Nat) : Option Token := do
    let t ← ts[i-1]?
    if t.text == "nameof" then
      let m ← query? ts (i-1)
      guard (m.next == ts.size)
      return {t with text := m.text}
    let .column col := t.role | none
    let index ← index? (ts.extract (i+1) (ts.size-1)) t.toSite
    let codes ← scope.codes.get.toOption
    let g ← (codes.atSite t.toSite).group? col.family
    let text ← (read codes g (ColumnName.mk g.family col.field).qualified index).toOption
    return {t with text,role := .ordinary}

/-- Bind a default in the supplier's vocabulary. An index has its own
    width. A value expression outside the index uses its receiver's width. -/
private def boundDefault? (f : DeclarationFamily) (owner : TypeNames) (display spell : String → String)
    (scope? : Option StaticWord.Scope) (preceding : Substitution.Bindings) (places : Std.HashSet String)
    (p : TemplateFormal) : Option (String × List String × List String) := do
  let raw ← p.default?
  let static := p.input matches .capture .constant
  let catalog := scope?.isSome && raw.contains ':'
  let call := raw.contains '('
  let named := f.statements && !f.assembly && !owner.isEmpty &&
    (if p.input matches .text then raw.front != '[' && call else call || raw.contains '.')
  guard (!(p.input matches .capture .place) && (scope?.isSome || named))
  let closed := static && (preceding.isEmpty ||
    (Substitution.scan raw preceding 0 0 ⟨"",{number := 0}⟩).origin.changes.isEmpty)
  guard (closed || catalog || named || call)
  let ts ← (lex f.file raw 1).toOption
  -- An interpolated input occupies one operand, even inside a type application.
  let holes := raw.contains '{'
  let unbrace := fun (terms : Array Token) (use : Nat → String → Bool) =>
    terms.mapIdx fun i t =>
      let key := slotName t.text
      if Family.inBraces t.text && use i key then {t with text := key} else t
  let bound := fun (_ : Nat) key => preceding.contains key || places.contains key
  if closed then
    let scope ← scope?
    let terms := if holes then unbrace (rowTemplate ts.pop) bound else ts.pop
    if let .ok n := StaticWord.named scope f.file terms ts[0]!.toSite then
      return (n.spelling {scope with lexical? := none},[],[])
  let scope := scope?.getD {}
  let query := fun (t : Token) => t.text matches "maskof" | "nameof"
  let queries := scope?.isSome && call && ts.any query
  guard (catalog || named || queries)
  let chars := raw.toList.toArray
  let ts := rowTemplate ts.pop
  let formulas := holes && call && Logical.CodeScope.Formula.present ts
  let codes? := if catalog || queries && formulas then scope.codes.get.toOption else none
  let (ts,labels) := if formulas then formulaTerms chars ts codes? preceding spell else (ts,{})
  let read := CodeColumns.readCell (if static then .integer else .operand)
  let terms ← if !catalog then some ts else do
    let codes ← codes?
    -- Capturing a value or place cannot change a catalog or column name.
    let words := if !holes || places.isEmpty then ts else
      unbrace ts fun i key => places.contains key && !preceding.contains key &&
        ((Codes.codeAt? key ts i codes).isSome || (i >= 3 && ts[i-3]!.text == "::" && ts[i-1]!.text == "."))
    openOperands? codes words (read codes) spell preceding places labels
  let index? := fixedIndex? scope (bound 0) chars
  let query? := defaultQuery? spell scope preceding index? chars
  let fixed? := fun xs => query? (catalogLabels xs labels)
  let terms := if catalog || queries then fixedSelections scope read index? fixed? terms else terms
  let named := named && (!formulas || p.input.captured || terms.any (·.text == "("))
  let operands := if holes && (named || queries) then unbrace terms bound else terms
  -- A composed type argument is one word for angle lookahead.
  let angles := if !named || !holes || !raw.contains '<' then operands else
    operands.map fun t =>
      if !t.text.contains '{' then t else
        let row := Substitution.scan t.text preceding 0 0 ⟨"",{number := 0}⟩
        if row.origin.changes.isEmpty && !computedName t.text then t else {t with text := "_"}
  let selectors := if queries then catalogLabels operands labels else operands
  let receivers := if static then {} else places
  let mut text := ""
  let mut roots := []
  let mut next := 0
  let mut bits : Std.HashMap Nat Nat := {}
  let mut books := []
  for i in [:terms.size] do
    if i < next then continue
    let token := terms[i]!
    if token.column > 1 && chars[token.column-2]!.isWhitespace then text := text.push ' '
    if queries then
      if query token then
        if let some m := query? selectors i then
          next := m.next
          text := text ++ m.text
          if let some key := m.supplier? then books := key :: books
          for (column,bit) in m.bits do bits := bits.insert column bit
          continue
      if let some bit := bits[token.column]? then
        text := text ++ toString bit
        continue
    if let .column col := token.role then
      let codes ← scope.codes.get.toOption
      let group? := (codes.atSite token.toSite).group? col.family
      let name := group?.elim col.family fun g => spell g.family
      text := text ++ name ++ "::" ++ col.field
      continue
    let selected := if named then defaultType? owner display scope? preceding receivers terms operands angles i else none
    let (stop,piece,refs) := selected.getD (i+1,token.text,[])
    next := stop
    text := text ++ piece
    roots := refs ++ roots
  guard (catalog || queries || !roots.isEmpty)
  return (text,roots,books)

/-- Read defaults in order. Without a value scope, follow only written types. -/
private def defaultArguments (f : DeclarationFamily) (owner : TypeNames) (display spell : String → String)
    (scope? : Option StaticWord.Scope) :
    Array TemplateFormal × List String × List String × Option Substitution.Bindings := Id.run do
  if !f.parameters.any (·.default?.isSome) then return (f.parameters,[],[],none)
  let extent := nominalExtent owner
  let digits := Core.deferredIndex fun _ =>
    if owner.isEmpty || !f.parameters.any (nameHole (·.contains '{')) then none else some (digitInputs f)
  let scalar? := fun key =>
    if digits.get.any (·.contains (Family.roleKey key)) then scope? else none
  let mut preceding : Substitution.Bindings := {}
  let mut places : Std.HashSet String := {}
  let mut args := #[]
  let mut used := []
  let mut books := []
  for p in f.parameters do
    let mut formal := p
    if let some (value,names,keys) := boundDefault? f owner display spell scope? preceding places p then
      formal := {p with default? := some value}
      used := names ++ used
      books := keys ++ books
    args := args.push formal
    -- Only runtime projections see places, including syntax that forwards one.
    if syntaxInput p then
      preceding := bindDefaultName extent f scalar? formal.default? preceding p
      if !p.input.captured && p.default?.any (fun name => places.contains (slotName name)) then
        places := places.insert p.key
    else places := places.insert p.key
  return (args,used,books,some preceding)

/-- A syntax default can supply both a declaration and the spelling of a
    member or a piece of a name. An issuer alone loses the second meaning. -/
private def declaredLabels (f : DeclarationFamily) : Std.HashSet String := Id.run do
  let mark := fun (used : Std.HashSet String) (text : String) (bare : Bool) => Id.run do
    if !text.contains '{' then return if bare then used.insert (slotName text) else used
    let ts := (lex f.file text 1).toOption.getD #[]
    let mut used := used
    for i in [:ts.size] do
      if Template.hole ts i then used := used.insert (Family.bindingName ts[i+1]!.text)
    return used
  let read := fun (used : Std.HashSet String) (text : String) => Id.run do
    unless text.contains '{' || text.contains '(' || text.contains '[' && text.contains ':' do return used
    let ts := rowTemplate ((lex f.file text 1).toOption.getD #[])
    let mut used := used
    for t in ts, i in [:ts.size] do
      if t.text.contains '{' then
        let whole := Family.inBraces t.text && Template.holeName (Family.unbraced t.text)
        if !whole || (i > 0 && ts[i-1]!.text matches "." | "::") then used := mark used t.text false
      else if t.text == "::" && ts[i+1]!.text == "[" then
        if let some stop := elementEnd? ts (i+2) ["]"] then
          let mut next := i+2
          for j in [i+2:stop] do
            if j < next then continue
            if let some (_,start) := Logical.CodeScope.Formula.head? ts j then
              next := Logical.Calls.through stop (fun k => ts[k]!.text != "}") start
            else used := mark used ts[j]!.text true
      else if t.text == "maskof" then
        if let some (_,args) := catalogArgs? ts i then
          for arg in args[1:] do
            let some j := arg.findIdx? (·.text != "(") | continue
            if (Logical.CodeScope.Formula.head? arg j).isNone then
              used := mark used arg[j]!.text (!operandLabelAt arg 0)
    return used
  let mut used := {}
  for p in f.parameters do
    if let .capture (.value (some ty)) := p.input then used := read used ty.val
  let mut labels := {}
  for p in f.parameters.toList.reverse do
    let some raw := p.default? | continue
    if !p.input.captured && used.contains p.key then
      labels := labels.insert p.key
      used := mark used raw true
    used := read used raw
  return labels

/-- Types named by the declared slots, without visiting a body or rendering a report. -/
def signatureRoots (f : DeclarationFamily) (defining : Source.FileExports)
    (defaults : Thunk StaticWord.Scope) : Except String (List String) := do
  if let some sig := completeSignature? f then
    let view ← readHeader f sig {} {visible := defining.nominals}
    return typeRoots view.roots
  if let some inputs := f.inputs? then return typeRoots (inputs.val.map (·.ty))
  -- A static operand can supply the digits of a declared type name.
  let counted := f.parameters.any fun p => p.input matches .capture .constant && p.default?.isSome
  let needs := fun (s : String) => if counted then s.contains '{' else computedName s
  let values? := if !defining.nominals.isEmpty && f.parameters.any (nameHole needs) then some defaults.get else none
  let (_,refs,_,names?) := defaultArguments f defining.nominals id id values?
  return (templateCaptures f defining (.pure {}) values? {} refs names?).2

def templateHeader (f : DeclarationFamily) (types : Thunk TypeNames := .pure {}) (render : String → String := id)
    (defining : Source.FileExports := {}) (labels : SignatureNames := {})
    (defaults? : Option StaticWord.Scope := none) : Except String TemplateSchema := do
  if let some sig := completeSignature? f then return ← wholeSchema f sig types.get labels
  let spell := labels.spell ∘ render
  let (kind,params,roots) := match f.inputs? with
    | some inputs => ("signature",groupParameters inputs types.get spell,inputs.val.map (·.ty))
    | none =>
      let roles := f.operandRoles.get
      let displayType := fun key => spell (types.get.getD key key)
      let (args,used,books,names?) := if defaults?.isNone then (f.parameters,[],[],none) else
        defaultArguments f defining.nominals displayType spell defaults?
      let suppliers := {roles with catalogs := books.foldl (·.insert ·) roles.catalogs}
      let (captures,roots) := templateCaptures f defining types defaults? suppliers used names?
      let lexical := Core.deferredIndex fun _ => declaredLabels f
      let params := args.mapIdx fun i p =>
        let data := templateParameter roles spell lexical p captures[p.key]?
        -- The whole member can supply its ordinal or any of its columns.
        let member? : Option String := do
          guard (!p.input.captured && p.default?.any String.isNat)
          let (family,label) ← Codes.parts? (← f.parameters[i]!.default?)
          let group ← (← (← defaults?).codes.get.toOption).group? family
          let name := Source.labelName label
          guard (group.attributes.isSome && group.byName.contains name)
          return spell group.family ++ "::" ++ name
        member?.elim data (data.setObjVal! "member" ∘ Json.str)
      (if f.statements then "fragment" else "family",params,roots)
  let data := Json.mkObj [
    ("kind",.str kind), ("public",toJson f.exported), ("parameters",.arr params),
    ("requires_body",toJson (f.statements && f.body.any Collection.bodyMarker))]
  let data := if f.locals.effects.isEmpty then data else
    data.setObjVal! "effects" (.arr (f.locals.effects.map templateEffect))
  return {data, types := roots}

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
  let schema ← templateHeader f row.types logicalType {nominals := row.defining} row.labels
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
