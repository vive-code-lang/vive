-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.TypeGroups
import Vive.Source.Word
import Vive.Source.Comments.Spans
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.Logical.Inputs
import Vive.Surface.Elaboration.Problem
import Vive.Core.IR.Word

/-! Typed local callers can determine missing word types for
    monomorphic private inputs. The resulting defaults retain the
    original source sites, modes and exits. -/
namespace Vive.Source.PrivateTypes

open Surface
open Surface.Frame.Logical (placeToken)

private def unmarked : List String → List String
  | "private" :: rest | "policy" :: rest | "pub" :: rest => rest
  | words => words

private structure Parameter where
  token : Token
  annotation : Option String
  deriving Inhabited

private structure Header where
  name : Token
  line : Nat
  params : Array Parameter
  inputs : Array Nat
  required : Nat
  holes : Array Nat
  positions : Std.HashMap String Nat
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

/-- The grouped reader retains the source site of every omission.
    Vacant places and taken inputs require a type at that site. -/
private inductive InputProfile where
  | group (name : Token) (params : Array Parameter)
  | required (place : Token)

private def inputs (defaults : Frame.PlaceTypes) : Parse InputProfile := do
  expect "private"; expect "fn"
  let name ← peek
  let (spelling,_) ← Frame.procedureName
  unless spelling == name.text do
    syntaxError name "private type inference requires a monomorphic procedure name"
  expect "("
  let mut params := #[]
  while (← peek).text != ")" do
    let mode ← Frame.Logical.parameterMode .inputs
    let first ← peek
    let (names,annotation) ← if Frame.Logical.opensInput first (← peekAt 1) then do
      let token ← if first.text == ".." then peekAt 1 else pure first
      let p ← Frame.Logical.openedParameter [")"] .inputs mode defaults
      pure ([token],some p.ty)
    else do
      let stop := ["=",")"]
      let names ← Frame.Logical.parameterNamesWith stop placeToken
      let ty ← Frame.Logical.annotation stop
      discard Frame.Logical.integerDefault?
      pure (names,ty)
    for token in names do
      let ty := annotation <|> defaults.lookup token.text
      if ty.isNone && ["out","take"].contains mode then return .required token
      params := params.push ⟨token,ty⟩
    unless ← accept "," do break
  expect ")"
  return .group name params

private def selected (path text : String) (line : Nat) (signatures : Frame.Logical.Signatures)
    (defaults : Frame.PlaceTypes) : Except String (Option Header) := do
  let tokens := (← Frame.Logical.prepareHeader path (← lexFrame path text line)).tokens
  let start := Frame.Logical.argumentStart tokens
  if tokens[start]?.any (fun t => [":","%"].contains t.text) || tokens[start+1]?.any (·.text == "%") then
    return none
  let tokens ← Frame.Logical.InputGroup.expand path signatures defaults tokens
  let read := fun types => (Pass.finish (Frame.Logical.parseHeader (some path) types) {path,tokens}).map Prod.fst
  let .ok (profile,_) := Pass.finish (inputs defaults) {path,tokens}
    | return ← (read defaults).map fun _ => none
  let (name,params) ← match profile with
    | .group n ps => pure (n,ps)
    | .required t => failAt path t.toSite "S_SYNTAX" "result and custody parameter types must remain explicit"
  -- Record omissions before the Core frame adds flow-typed results.
  let mut holes := #[]
  let mut temporary := defaults
  for p in params, i in [:params.size] do
    if p.annotation.isNone then
      holes := holes.push i
      temporary := {temporary with named := temporary.named.insert p.token.text "word"}
  -- Placeholders expose only the authored frame; missing solver cells stay open.
  let checked ← read temporary
  unless checked.expression.isEmpty do
    if holes.isEmpty then return none
    failAt path name.toSite "S_UNSUPPORTED" "inferred private helpers require a separate body"
  let mut all := params
  let mut positions : Std.HashMap String Nat := {}
  for p in params, i in [:params.size] do
    positions := positions.insert p.token.text i
  for f in checked.declaration.procedure.get!.frame.formals do
    unless positions.contains f.name do
      let token := (tokens.find? (·.text == f.name)).getD name
      positions := positions.insert f.name all.size
      all := all.push ⟨token,f.type⟩
  let mut live := #[]
  let mut required := 0
  for input in checked.inputs do
    let some i := positions[input.name]? |
      failAt path name.toSite "S_SIGNATURE" "logical input is absent from its authored frame"
    live := live.push i
    if input.defaultValue?.isNone then required := live.size
  return some ⟨name,line,all,live,required,holes,positions⟩

private def top (text : String) : Bool := Rows.topLevel text.toSubstring

private def headers (path : String) (spans : Comments.Spans) (groups : Frame.InputScope) :
    Except String (Array Header × Std.HashSet String × Std.HashSet String) := do
  let mut out := #[]
  let mut names := {}
  let mut ambiguous := {}
  let mut scope : Frame.HeaderScope := {defaults := {groups}}
  let mut section_ := Rows.Section.declarations
  for (text,line) in spans do
    let (next,header) := section_.advance text.toSubstring
    section_ := next
    unless header do continue
    let words := Source.tokens text
    if words.isEmpty then continue
    let raw := unmarked words
    let short := Bodies.shortHead text.toSubstring
    if short || ["fn","proc"].contains (raw.head!) then
      if let some name := raw[if short then 0 else 1]? then
        let bare := ((name.splitOn "<").head!.splitOn ":").head!
        let bare := Frame.symbolText ((Site.atPosition line 1).token bare)
        if names.contains bare then ambiguous := ambiguous.insert bare
        names := names.insert bare
    if Bodies.isPlaceDeclaration text.toSubstring then
      let defaults ← Frame.Logical.placeTypes path line text scope.defaults
      scope := {scope with defaults}
    else if Bodies.isSignatureDeclaration text.toSubstring then
      scope ← Frame.Logical.scopedSignature scope path (← lexFrame path text line)
    else if Bodies.privateHead text.toSubstring then
      if let some h ← selected path text line scope.signatures scope.defaults then out := out.push h
  return (out,names,ambiguous)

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

/-- Close the local component around holes in both directions. This pass only
    discovers candidate edges; each participating call is parsed and checked below.
    Unrelated typed private declarations are not subjected to this profile. -/
private def graph (path : String) (spans : Comments.Spans) (hs : Array Header)
    (byName : Std.HashMap String Nat) (byLine : Std.HashMap Nat Nat) :
    Except String (Std.HashSet Nat) := do
  let mut helper : Option Nat := none
  let mut adjacent : Array (Array Nat) := Array.replicate hs.size #[]
  for (text,line) in spans do
    let words := Source.tokens text
    if words.isEmpty then continue
    if top text then
      helper := byLine[line]?
      continue
    let some caller := helper | continue
    let tokens ← lexFrame path text line
    for i in [:tokens.size-1] do
      let some callee := byName[Frame.symbolText tokens[i]!]? | continue
      if tokens[i+1]!.text == "(" || (i == 1 && tokens[0]!.text == "call") then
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
  return active

private def directCall (path : String) (tokens : Array Token) : Except String (Token × Array Token) := do
  let parse : Parse Expr := do
    let e ← Surface.expression
    expect "<eof>"
    return e
  let (expression,_) ← Pass.finish parse {path,tokens := Frame.Logical.markedInputs tokens,logicalFrame := true}
  let expression := match expression with | .propagate _ e => e | e => e
  let .call target args := expression |
    failAt path tokens[0]!.toSite "S_UNSUPPORTED" "expected a direct private helper call statement"
  let mut actuals := #[]
  for arg in args do
    let arg := match arg with
      | .unary op e => if ["edit","move","&"].contains op.text then e else arg
      | _ => arg
    let .name actual := arg |
      failAt path arg.site "S_UNSUPPORTED" "private graph arguments require direct formal places"
    actuals := actuals.push actual
  return (target,actuals)

private def constraints (path : String) (spans : Comments.Spans) (hs : Array Header) (names : Std.HashSet String)
    (byName : Std.HashMap String Nat) (byLine : Std.HashMap Nat Nat)
    (active : Std.HashSet Nat) : Except String (Array Equality) := do
  let mut family : Option Catalog := none
  let mut helper : Option Nat := none
  let mut caller := false
  let mut known : Std.HashMap String Ty := {}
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
        helper := none
        continue
    let words := Source.tokens text
    if words.isEmpty then continue
    let raw := unmarked words
    let fileGroup := fileGroupDirective row
    if top text && (fileGroup || ["import","include"].contains words.head! || raw.head?.any (["extern","foreign"].contains ·)) then
      let ts ← lexFrame path text line
      failAt path ts[0]!.toSite "S_UNSUPPORTED" "private type inference requires local call metadata without imports or foreign declarations"
    if top text && Bodies.functionHead row then
      helper := byLine[line]?
      caller := false
      known := {}
      continue
    if top text && raw.head? == some "proc" then
      helper := none
      let rest := raw.drop 2
      let frame ← Signature.parse (if rest.head? == some "cold" then rest.drop 1 else rest)
      caller := frame.entry.length == frame.formals.length
      known ← if caller then seed path text line frame {} else pure {}
      continue
    if words == ["end"] then
      helper := none; caller := false; known := {}; continue
    if top text then helper := none
    let tokens ← lexFrame path text line
    if let some from_ := helper then
      if active.contains from_ then
        let occurrence := tokens.find? (fun t =>
          (byName[Frame.symbolText t]?.map active.contains).getD false)
        if let some occurrence := occurrence then
          let (target,actuals) ← directCall path tokens
          let some which := byName[Frame.symbolText target]? |
            failAt path occurrence.toSite "S_UNSUPPORTED" "selected helper used outside the direct call target"
          let h := hs[which]!
          -- The new graph edge profile infers words only. Keep explicitly
          -- non-word/owning frames on the ordinary fully annotated path.
          for node in #[hs[from_]!,h] do
            unless node.params.all (fun p => p.annotation.all (· == "word")) do
              failAt path target.toSite "S_UNSUPPORTED" "private graph calls require word formal contracts"
          unless h.required <= actuals.size && actuals.size <= h.inputs.size do
            failAt path target.toSite "S_SIGNATURE" "private helper call arity differs from its authored inputs"
          for i in [:actuals.size] do
            let actual := actuals[i]!
            let some parameter := hs[from_]!.positions[actual.text]? |
              failAt path actual.toSite "S_INFERENCE" "private graph actual requires an authored formal place"
            out := out.push ⟨which,h.inputs[i]!,actual,.formal from_ parameter⟩
          continue
        callFree path tokens names
        continue
    if caller && words.head? == some "locals" then
      let frame ← Signature.parse (Signature.words (sharedTypes (words.drop 1)) ["="] ["="])
      known ← seed path text line frame known
    let some occurrence := tokens.find? (fun t =>
      (byName[Frame.symbolText t]?.map active.contains).getD false) | continue
    unless caller && words.head? == some "call" do
      failAt path occurrence.toSite "S_UNSUPPORTED" "inferred helper requires a direct positional caller"
    let ((target,actuals),_) ← Pass.finish readCall {path,tokens}
    let some which := byName[target.text]? |
      failAt path occurrence.toSite "S_UNSUPPORTED" "selected helper used outside the direct call target"
    let h := hs[which]!
    unless actuals.size == h.params.size do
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
    Local direct helper calls unify exact formal cells; explicit typed
    headers and physical callers supply grounds. Bodies never choose defaults.
    Imports/foreign declarations, inline bodies, nested/compound operations and
    parenthesized control heads require explicit private types in this profile. -/
def infer (path source : String) (groups : Frame.InputScope := {}) : Except String (Std.HashMap Nat Frame.PlaceTypes) := do
  -- The ordinary reader requests inference only for an incomplete header.
  -- Collect its possible typed anchors in the same lexical pass.
  let spans := Comments.spans source
  let (hs,names,ambiguous) ← headers path spans groups
  if hs.all (·.holes.isEmpty) then return {}
  let mut byName : Std.HashMap String Nat := {}
  let mut byLine : Std.HashMap Nat Nat := {}
  for i in [:hs.size] do
    byName := byName.insert hs[i]!.name.text i
    byLine := byLine.insert hs[i]!.line i
  let active ← graph path spans hs byName byLine
  for i in [:hs.size] do
    let h := hs[i]!
    if active.contains i && ambiguous.contains h.name.text then
      failAt path h.name.toSite "S_DUPLICATE" "ambiguous private helper name"
  let equalities ← constraints path spans hs names byName byLine active
  let solve : Elaboration.Solve (Std.HashMap Nat Frame.PlaceTypes) := do
    let mut cells : Array (Array Elaboration.Var) := #[]
    for h in hs do
      cells := cells.push (← h.params.mapM fun p => Elaboration.fresh (p.annotation.map physical))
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
      for i in h.holes do
        let p := h.params[i]!
        let ty ← Elaboration.known p.token.toSite cells[j]![i]! "unresolved private type hole; annotate explicitly"
        unless ty == .rawWord do
          Elaboration.atSite p.token.toSite "S_UNSUPPORTED" "only exact physical word input types can be inferred"
        overlay := {overlay with named := overlay.named.insert p.token.text "word"}
      result := result.insert h.line overlay
    return result
  return (← Pass.finish solve {env := {},path}).1

end Vive.Source.PrivateTypes
