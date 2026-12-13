-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.TypeGroups
import Vive.Source.LocalNames
import Vive.Source.Word
import Vive.Source.Comments.Spans
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.Logical.Inputs
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Frame.LocalSyntax
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.Range
import Vive.Surface.Elaboration.Problem
import Vive.Core.IR.Word

/-! Typed local callers can determine missing word types for
    monomorphic private inputs. The resulting defaults retain the
    original source sites, modes and exits. -/
namespace Vive.Source.PrivateTypes

open Surface
open Surface.Frame.Logical (placeToken)

private def unmarked : List String → List String
  | "pub" :: "policy" :: rest | "pub" :: rest => rest
  | words => words

local instance [Inhabited α] : Inhabited (Thunk α) := ⟨.pure default⟩

private structure Header where
  name : Token
  line : Nat
  types : Array (Option String)
  liveSlots : Array Nat
  inputs : List Frame.Logical.Parameter
  required : Nat
  holes : Array (Nat × Token)
  positions : Std.HashMap String Nat
  groups : InputGroups
  places : Thunk (Std.HashSet String)
  wordsOnly : Bool
  deriving Inhabited

private inductive Evidence where
  | ground (type : Ty)
  | formal (helper parameter : Nat)
  deriving Inhabited

private structure Equality where
  helper : Nat
  parameter : Nat
  actual : Token
  evidence : Evidence
  deriving Inhabited

private def physical (spelling : String) : Ty :=
  if spelling == "word" then .rawWord else .named spelling

/-- Only an incomplete input list needs an overlay. Typed groups keep
    their declaration, and each omission retains its own source site. -/
private inductive Omissions where
  | places (unknown : Array Token)
  | required (place : Token)

private def omissions (defaults : Frame.PlaceTypes) : Parse Omissions := do
  expect "("
  let mut unknown := #[]
  while (← peek).text != ")" do
    if ← accept "<inputs>" then
      discard placeToken
      expect "("
      discard <| Frame.Logical.parameters [")"] .inputs defaults
      expect ")"
    else if ["<captured>","&"].contains (← peek).text then
      discard <| Frame.Logical.parameterGroup [")"] .inputs defaults
    else
      let mode ← Frame.Logical.parameterMode .inputs
      if Frame.Logical.opensInput (← peek) (← peekAt 1) then
        discard <| Frame.Logical.openedParameter [")"] .inputs mode defaults
      else
        let stop := ["=",")"]
        let names ← Frame.Logical.parameterNamesWith stop placeToken
        let ty ← Frame.Logical.annotation stop
        discard Frame.Logical.integerDefault?
        if ty.isNone then
          for token in names do
            if (defaults.lookup token.text).isSome then continue
            if ["out","take"].contains mode then return .required token
            unknown := unknown.push token
    unless ← accept "," do break
  expect ")"
  return .places unknown

private def selected (path text : String) (line : Nat) (signatures : Frame.Logical.Signatures)
    (defaults : Frame.PlaceTypes) (inferInputs := true) : Except String (Option Header) := do
  let prepared ← Frame.Logical.prepareHeader path (← lexFrame path text line)
  let tokens ← Frame.Logical.substitute path prepared.tokens signatures defaults ""
  let index := Frame.Logical.nameIndex tokens
  let start := Frame.Logical.argumentStart tokens
  if tokens[start+1]?.any (·.text == "%") then return none
  let read := fun types => (Pass.finish (Frame.Logical.parseHeader (some path) types (!inferInputs)) {path,tokens}).map Prod.fst
  if tokens[index+1]?.any (·.text == "<") then return ← (read defaults).map fun _ => none
  let name := tokens[index]!
  let unknown ← if !inferInputs || defaults.defaultType.isSome then pure #[] else
    match Pass.finish (omissions defaults) {path,tokens,pos := start} with
    | .ok (.required t,_) => failAt path t.toSite "S_SYNTAX" "result and custody parameter types must remain explicit"
    | .ok (.places slots,_) => pure slots
    | .error _ => pure #[]
  let named := unknown.foldl (fun m t => m.insert t.text "word") defaults.named
  let checked ← read {defaults with named}
  unless checked.expression.isEmpty do
    if unknown.isEmpty then return none
    failAt path name.toSite "S_UNSUPPORTED" "inferred private helpers require a separate body"
  -- The frame keeps the source order, then appends fresh exit places.
  -- Provisional words locate the missing inputs but supply no evidence.
  let slots := checked.declaration.procedure.get!.frame.formals
  let count := slots.length
  let mut types := Array.mkEmpty count
  let mut holes := Array.mkEmpty unknown.size
  let mut positions : Std.HashMap String Nat := .emptyWithCapacity count
  for f in slots do
    let i := types.size
    positions := positions.insert f.name i
    if let some t := unknown[holes.size]? then
      if f.name == t.text then
        holes := holes.push (i,t)
        types := types.push none
        continue
    types := types.push f.type
  let mut live := Array.mkEmpty checked.inputs.length
  let mut required := 0
  for input in checked.inputs do
    let some i := positions[input.name]? |
      failAt path name.toSite "S_SIGNATURE" "logical input is absent from its authored frame"
    live := live.push i
    if input.defaultValue?.isNone then required := live.size
  let groups := checked.inputGroups
  -- A relay can make many marked calls using the same lexical scope.
  let places := Thunk.mk fun _ =>
    let names : Std.HashSet String := .emptyWithCapacity (positions.size + groups.widths.size)
    let names := positions.fold (fun acc name _ => acc.insert name) names
    groups.widths.fold (fun acc name _ => acc.insert name) names
  let wordsOnly := types.all (·.all (· == "word"))
  return some {name,line,types,liveSlots := live,inputs := checked.inputs,required,holes,positions,groups,places,wordsOnly}

private def top (text : String) : Bool := Rows.topLevel text.toSubstring

private abbrev Anchor := Thunk (Except String (Option Header))

private structure Declarations where
  helpers : Array Header
  names : Std.HashSet String
  ambiguous : Std.HashSet String
  anchors : Std.HashMap Nat Anchor

private def headers (path : String) (spans : Comments.Spans) (groups : Frame.InputScope) :
    Except String Declarations := do
  let mut out := #[]
  let mut names := {}
  let mut ambiguous := {}
  let mut anchors := {}
  let mut scope : Frame.HeaderScope := {defaults := {groups}}
  let mut parents := []
  let mut section_ := Rows.Section.declarations
  for (text,line) in spans do
    let (next,header) := section_.advance text.toSubstring
    section_ := next
    unless header do continue
    let words := Source.tokens text
    if words.isEmpty then continue
    let raw := unmarked words
    if ["fn","proc"].contains (raw.head!) then
      if let some name := raw[1]? then
        let bare := ((name.splitOn "<").head!.splitOn ":").head!
        let bare := Frame.symbolText ((Site.atPosition line 1).token bare)
        if names.contains bare then ambiguous := ambiguous.insert bare
        names := names.insert bare
    if Bodies.isNamespace text.toSubstring then parents := scope.defaults :: parents
    else if Bodies.isNamespaceEnd text.toSubstring then
      scope := {scope with defaults := {parents.head! with groups := scope.defaults.groups}}
      parents := parents.tail!
    else if Bodies.isPlaceDeclaration text.toSubstring then
      let defaults ← Frame.Logical.placeTypes path line text scope.defaults
      scope := {scope with defaults}
    else if Bodies.isSignatureDeclaration text.toSubstring then
      scope ← Frame.Logical.scopedSignature scope path (← lexFrame path text line)
    else if Bodies.privateHead text.toSubstring then
      if let some h ← selected path text line scope.signatures scope.defaults then out := out.push h
    else if Bodies.functionHead text.toSubstring then
      -- Keep the declaration scope, but read a public contract only when
      -- this body supplies an actual to a selected private component.
      let read := Thunk.mk fun _ => selected path text line scope.signatures scope.defaults false
      anchors := anchors.insert line read
  return ⟨out,names,ambiguous,anchors⟩

private def readCall : Parse (Token × Array Token) := do
  expect "call"
  let target ← placeToken
  let mut actuals := #[]
  while (← peek).text != "->" do actuals := actuals.push (← placeToken)
  expect "->"; discard placeToken; discard placeToken; expect "<eof>"
  return (target,actuals)

/-- A parsed type supplies evidence for each name in its group. An untyped
    place supplies none, so a missing type is reported at the call site. -/
private def seed (path text : String) (line : Nat) (frame : Signature)
    (known : Std.HashMap String Ty) : Except String (Std.HashMap String Ty) := do
  let mut out := known
  for f in frame.formals do
    let some ty := f.type | continue
    if out.contains f.name then
      let tokens ← lexFrame path text line
      let site := (tokens.find? (·.text == f.name)).getD tokens[0]!
      failAt path site.toSite "S_DUPLICATE" s!"duplicate explicit caller place '{f.name}'"
    out := out.insert f.name (physical ty)
  return out

/-- Recognize the existing parenthesized scalar word primitives, not arbitrary
    callees. Unknown/imported operations never become assumed pure primitives. -/
private def primitive (path : String) (tokens : Array Token) (start : Nat)
    (names : Std.HashSet String) : Except String Unit := do
  let token := tokens[start]!
  let head := Frame.symbolText token
  if names.contains head then
    failAt path token.toSite "S_UNSUPPORTED" "inferred private helpers cannot call authored procedures"
  unless (Core.IR.Bin.common? head).isSome do
    failAt path token.toSite "S_UNSUPPORTED" "unsupported callee in an inferred private helper"
  let (args,_) ← Pass.finish Frame.parseArguments {path,tokens,pos := start+1}
  unless args.length == 3 do
    failAt path token.toSite "S_UNSUPPORTED" "expected a direct scalar word primitive"

private def callFree (path : String) (tokens : Array Token) (names : Std.HashSet String) : Except String Unit := do
  let parentheses := tokens.any (·.text == "(")
  let mut operation : Option Nat := none
  for i in [:tokens.size-1] do
    let t := tokens[i]!
    let head := Frame.symbolText t
    if ["call","invoke","tail","fork","bind"].contains head then
      failAt path t.toSite "S_UNSUPPORTED" "inferred private helpers must be call-free"
    -- Compound/unknown callees cannot hide behind generic or qualified heads.
    -- This narrow profile also refuses ambiguous compound heads before grouping.
    if Identifier.valid head (allowHyphen := true) &&
        (tokens[i+1]!.text == "(" || (parentheses && ["<","."].contains tokens[i+1]!.text)) then
      if operation.isSome then
        failAt path t.toSite "S_UNSUPPORTED" "nested or compound operations require explicit private types"
      operation := some i
  if let some start := operation then primitive path tokens start names

private structure CallSites where
  tokens : Array Token
  targets : Array (Nat × Token)

/-- A word can name both a place and a procedure. Only call targets
    connect helpers, including in statements with space-separated inputs. -/
private def callSites? (path text : String) (line : Nat) (words : List String)
    (byName : Std.HashMap String Nat) : Except String (Option CallSites) := do
  let physical := Targets.names words
  if physical.isEmpty && !text.contains '(' && !words.any byName.contains then return none
  let tokens ← lexFrame path text line
  let spaced := physical.isEmpty && !tokens[1]?.any (·.text == "(")
  let tokens := if spaced then Frame.Logical.placeCalls tokens else tokens
  let mut targets := #[]
  for i in [:tokens.size-1] do
    let next := tokens[i+1]!.text
    if physical.isEmpty && next != "(" && next != "<" then continue
    if i > 0 && tokens[i-1]!.text == "." then continue
    let t := tokens[i]!
    let name := Frame.symbolText t
    let some n := byName[name]? | continue
    if physical.contains name || next == "(" || (next == "<" && (Parser.angleEnd tokens (i+2) 1).isSome) then
      targets := targets.push (n,t)
  return if targets.isEmpty then none else some ⟨tokens,targets⟩

private structure Component where
  active : Std.HashSet Nat
  calls : Std.HashMap Nat CallSites

/-- Close the local component around holes in both directions. This pass only
    discovers candidate edges; each participating call is parsed and checked below.
    Unrelated typed private declarations are not subjected to this profile. -/
private def graph (path : String) (spans : Comments.Spans) (hs : Array Header)
    (byName : Std.HashMap String Nat) (byLine : Std.HashMap Nat Nat) :
    Except String Component := do
  let mut helper : Option Nat := none
  let mut calls : Std.HashMap Nat CallSites := {}
  let mut adjacent : Array (Array Nat) := Array.replicate hs.size #[]
  for (text,line) in spans do
    if top text then
      if let some h := byLine[line]? then helper := some h
      else if !(Source.tokens text).isEmpty then helper := none
      continue
    let some caller := helper | continue
    let some sites ← callSites? path text line (Source.tokens text) byName | continue
    calls := calls.insert line sites
    for (callee,_) in sites.targets do
      adjacent := adjacent.modify caller (·.push callee)
      adjacent := adjacent.modify callee (·.push caller)
  let mut active : Std.HashSet Nat := {}
  let mut reachable : Array Nat := #[]
  for i in [:hs.size] do
    if !hs[i]!.holes.isEmpty then
      active := active.insert i
      reachable := reachable.push i
  let mut pos := 0
  while pos < reachable.size do
    let node := reachable[pos]!
    pos := pos+1
    for next in adjacent[node]! do
      unless active.contains next do
        active := active.insert next
        reachable := reachable.push next
  return ⟨active,calls⟩

private abbrev Shadows := List (Nat × String)

/-- A nested declaration can reuse a formal spelling. Keep its lexical
    margin so leaving the block restores the formal for later calls. -/
private def rememberLocals (path : String) (tokens : Array Token) (h : Header) (hidden : Shadows) :
    Except String Shadows := do
  let head := tokens[0]!
  let explicit := head.text == "let" && !tokens[1]?.any (fun t => t.text == "(" || t.text == "..")
  let index := head.text == "for" && tokens[2]?.any (·.text == "in")
  unless index || explicit || tokens.any (·.text == ":=") do return hidden
  let remember := fun (seen : Shadows) (t : Token) =>
    let margin := if index then head.column + 1 else head.column
    if h.positions.contains t.text || h.groups.widths.contains t.text then (margin,t.text) :: seen else seen
  if index then return remember hidden tokens[1]!
  if tokens[1]?.any (·.text == ":=") then return remember hidden head
  let c : Cursor := {path,tokens,logicalFrame := true}
  unless explicit do
    let shape := Frame.localHead c
    if shape matches .tuple || tokens[1]?.any (·.text == ",") then
      let ((names,fresh),_) ← Pass.finish Frame.tupleHead c
      return if fresh then names.foldl remember hidden else hidden
    unless shape matches .typed _ do return hidden
  let read : Parse Shadows := do
    if explicit then discard take
    let mut seen := hidden
    repeat
      let (first,rest) ← if !explicit && (Frame.Logical.viewInitializer? tokens (← get).pos).isSome then do
          discard take
          pure (← Frame.parseName,[])
        else Frame.localNames Frame.parseName
      seen := (first :: rest).foldl remember seen
      discard Frame.localAnnotation
      -- Only destinations can hide a formal. The initializer may use
      -- other body locals and is read later in its complete scope.
      let mut depth := 0
      repeat
        let t := (← peek).text
        if t == "<eof>" || (depth == 0 && t == ",") then break
        if t == "(" || t == "[" then depth := depth+1
        else if t == ")" || t == "]" then depth := depth-1
        discard take
      unless ← accept "," do break
    return seen
  return (← Pass.finish read c).1

private def formal? (groups : InputGroups) (arg : Expr) : Option Token := do
  if let .name t := arg then return t
  let (.name root,fields) := Frame.fieldPath arg | none
  let name ← groups.members[".".intercalate (root.text :: fields)]?
  return {root with text := name}

private def directCall (path : String) (tokens : Array Token) (caller : Header) :
    Except String (Token × Array Expr) := do
  let parse : Parse Expr := do
    let e ← Surface.expression
    expect "<eof>"
    return e
  let placeNames := if tokens.any (fun t => transferWord t.text) then caller.places.get else {}
  let pos := if tokens[0]!.text == "return" then 1 else (Frame.Logical.Calls.testHead? tokens 0).getD 0
  let (expression,_) ← Pass.finish parse {path,pos,tokens := Frame.Logical.markedInputs tokens,logicalFrame := true,placeNames}
  let expression := match expression with | .propagate _ e => e | e => e
  let .call target args := expression |
    failAt path tokens[0]!.toSite "S_UNSUPPORTED" "expected a direct private helper call statement"
  return (target,args)

/-- Apply the ordinary positional prefix, ordered labels and defaults.
    An omitted literal contributes no constraint to the private type graph. -/
private def namedInputs (h : Header) (args : Array Expr) : Except String (List (Option Expr)) := do
  let named := fun (e : Option Expr) => (e.bind Frame.namedArgument?).map fun (t,arg) => (t,some arg)
  Frame.namedSuffix "input" h.inputs Frame.Logical.Parameter.label (args.toList.map some) named
    (fun p => p.defaultValue?.map fun _ => none)

private def connect (path : String) (hs : Array Header) (byName : Std.HashMap String Nat)
    (caller : Header) (from_ : Option Nat) (sites : CallSites) (out : Array Equality)
    (hidden : Shadows := []) : Except String (Array Equality) := do
  let (target,args) ← directCall path sites.tokens caller
  let some which := byName[Frame.symbolText target]? |
    failAt path sites.targets[0]!.2.toSite "S_UNSUPPORTED" "selected helper used outside the direct call target"
  let callee := hs[which]!
  unless callee.wordsOnly && (from_.isNone || caller.wordsOnly) do
    failAt path target.toSite "S_UNSUPPORTED" "private graph calls require word formal contracts"
  let edge : Nat → Expr → Except String Equality := fun slot arg => do
    let arg := match arg with
      | .unary op e => if transferWord op.text || op.text == "&" then e else arg
      | _ => arg
    if !hidden.isEmpty then
      if let (.name root,_) := Frame.fieldPath arg then
        if hidden.any (fun e => e.2 == root.text) then
          failAt path root.toSite "S_INFERENCE" s!"local '{root.text}' hides a formal. Declare the input types of '{target.text}'"
    let some actual := formal? caller.groups arg |
      failAt path arg.site "S_UNSUPPORTED" "private graph arguments require direct formal places"
    let some parameter := caller.positions[actual.text]? |
      failAt path actual.toSite "S_INFERENCE" "private graph actual requires an authored formal place"
    if let some id := from_ then return ⟨which,slot,actual,.formal id parameter⟩
    let some ty := caller.types[parameter]! |
      failAt path actual.toSite "S_INFERENCE" "private helper actual requires a typed caller place"
    return ⟨which,slot,actual,.ground (physical ty)⟩
  let mut out := out
  if args.any (fun a => (Frame.namedArgument? a).isSome) then
    let bound ← match namedInputs callee args with
      | .ok xs => pure xs
      | .error why => failAt path target.toSite "S_SIGNATURE" why
    for arg in bound, slot in callee.liveSlots do
      if let some value := arg then out := out.push (← edge slot value)
  else
    unless callee.required <= args.size && args.size <= callee.liveSlots.size do
      failAt path target.toSite "S_SIGNATURE" "private helper call arity differs from its authored inputs"
    for arg in args, slot in callee.liveSlots do
      out := out.push (← edge slot arg)
  return out

private inductive Caller where
  | none
  | helper (index : Nat)
  | logical (read : Anchor) (margin : Option Nat)
  | physical (known : Std.HashMap String Ty)

private def constraints (path : String) (spans : Comments.Spans) (decls : Declarations)
    (byName : Std.HashMap String Nat) (byLine : Std.HashMap Nat Nat)
    (component : Component) : Except String (Array Equality) := do
  let hs := decls.helpers
  let mut family : Option Catalog := none
  let mut caller := Caller.none
  let mut hidden : Shadows := []
  let mut out := #[]
  for (text,line) in spans do
    let row := text.toSubstring
    match Catalog.position family row with
    | .member => continue
    | .terminator =>
      family := none
      continue
    | .outside =>
      family := catalogAt? row
      if family.isSome then
        caller := .none
        continue
    if let some index := byLine[line]? then
      caller := .helper index
      hidden := []
      continue
    -- Retained helper calls have already been tokenized as body rows.
    if let .helper i := caller then
      if !hidden.isEmpty && !row.trimLeft.isEmpty then
        let column := (row.takeWhile Char.isWhitespace).bsize + 1
        hidden := hidden.dropWhile (fun e => e.1 > column)
      if let some sites := component.calls[line]? then
        if component.active.contains i then
          out ← connect path hs byName hs[i]! (some i) sites out hidden
        continue
    let words := Source.tokens text
    if words.isEmpty then continue
    let raw := unmarked words
    if top text then
      if fileGroupDirective row || ["import","include"].contains words.head! || raw.head?.any (["extern","foreign"].contains ·) then
        let ts ← lexFrame path text line
        failAt path ts[0]!.toSite "S_UNSUPPORTED" "private type inference requires local call metadata without imports or foreign declarations"
      if Bodies.functionHead row then
        caller := decls.anchors[line]?.elim .none (fun read => .logical read none)
        continue
      if raw.head? == some "proc" then
        let rest := raw.drop 2
        let frame ← Signature.parse (if rest.head? == some "cold" then rest.drop 1 else rest)
        caller ← if frame.entry.length == frame.formals.length then
            pure (.physical (← seed path text line frame {}))
          else pure .none
        continue
      unless caller matches .physical _ do caller := .none
    if words == ["end"] then caller := .none; continue
    if let .logical read none := caller then
      caller := .logical read (some (row.takeWhile Char.isWhitespace).bsize)
    if let .helper i := caller then
      if component.active.contains i then
        let tokens ← lexFrame path text line
        callFree path tokens decls.names
        hidden ← rememberLocals path tokens hs[i]! hidden
      continue
    if let .physical known := caller then
      if words.head? == some "locals" then
        let frame ← Signature.parse (Signature.words (sharedTypes (words.drop 1)) ["="] ["="])
        caller := .physical (← seed path text line frame known)
    let some sites ← callSites? path text line words byName | continue
    let some (_,occurrence) := sites.targets.find? (fun x => component.active.contains x.1) | continue
    if let .logical read margin := caller then
      let some header ← read.get |
        failAt path occurrence.toSite "S_UNSUPPORTED" "private helper requires a typed, separate logical caller"
      -- Nested bindings can shadow a formal with a different type.
      unless margin == some (row.takeWhile Char.isWhitespace).bsize do
        failAt path occurrence.toSite "S_INFERENCE" "annotate private helper inputs when calling from a nested public scope"
      out ← connect path hs byName header none sites out
      continue
    let (.physical known, some "call") := (caller,words.head?) |
      failAt path occurrence.toSite "S_UNSUPPORTED" "inferred helper requires a direct positional caller"
    let ((target,actuals),_) ← Pass.finish readCall {path,tokens := sites.tokens}
    let some which := byName[target.text]? |
      failAt path occurrence.toSite "S_UNSUPPORTED" "selected helper used outside the direct call target"
    let h := hs[which]!
    unless actuals.size == h.types.size do
      failAt path target.toSite "S_SIGNATURE" "private helper call arity differs from its authored frame"
    for i in [:actuals.size] do
      let actual := actuals[i]!
      let some ty := known[actual.text]? |
        failAt path actual.toSite "S_INFERENCE" "private helper actual requires an explicitly typed physical caller place"
      out := out.push ⟨which,i,actual,.ground ty⟩
  return out

/-- Infer only missing private monomorphic word input types. The returned map is
    per original header line and contains only named entries, never a default.
    Apply it to both header passes; leave body defaults and source bytes intact.
    Direct private calls unify exact formal cells. Typed callers supply
    ground contracts from their declarations. Bodies never choose defaults.
    Imports/foreign declarations, inline bodies, nested/compound operations and
    parenthesized control heads require explicit private types in this profile. -/
def infer (path source : String) (groups : Frame.InputScope := {}) : Except String (Std.HashMap Nat Frame.PlaceTypes) := do
  -- The ordinary reader requests inference only for an incomplete header.
  -- Collect its possible typed anchors in the same lexical pass.
  let spans := Comments.spans source
  let decls ← headers path spans groups
  let hs := decls.helpers
  if hs.all (·.holes.isEmpty) then return {}
  let mut byName : Std.HashMap String Nat := {}
  let mut byLine : Std.HashMap Nat Nat := {}
  for i in [:hs.size] do
    byName := byName.insert hs[i]!.name.text i
    byLine := byLine.insert hs[i]!.line i
  let component ← graph path spans hs byName byLine
  let active := component.active
  for i in [:hs.size] do
    let h := hs[i]!
    if active.contains i && decls.ambiguous.contains h.name.text then
      failAt path h.name.toSite "S_DUPLICATE" "ambiguous private helper name"
  let equalities ← constraints path spans decls byName byLine component
  let solve : Elaboration.Solve (Std.HashMap Nat Frame.PlaceTypes) := do
    let mut cells : Array (Array Elaboration.Var) := #[]
    for i in [:hs.size] do
      let vars ← if active.contains i then hs[i]!.types.mapM fun ty => Elaboration.fresh (ty.map physical)
        else pure #[]
      cells := cells.push vars
    for eq in equalities do
      let evidence ← match eq.evidence with
        | .ground ty => Elaboration.fresh (some ty)
        | .formal helper parameter => pure cells[helper]![parameter]!
      Elaboration.unify eq.actual.toSite cells[eq.helper]![eq.parameter]! evidence
    let mut result := {}
    for j in [:hs.size] do
      if !active.contains j then continue
      let h := hs[j]!
      let mut overlay : Frame.PlaceTypes := {}
      for (i,t) in h.holes do
        let ty ← Elaboration.known t.toSite cells[j]![i]! "unresolved private type hole; annotate explicitly"
        unless ty == .rawWord do
          Elaboration.atSite t.toSite "S_UNSUPPORTED" "only exact physical word input types can be inferred"
        overlay := {overlay with named := overlay.named.insert t.text "word"}
      result := result.insert h.line overlay
    return result
  return (← Pass.finish solve {env := {},path}).1

end Vive.Source.PrivateTypes
