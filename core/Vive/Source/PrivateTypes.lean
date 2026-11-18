-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import Vive.Surface.Elaboration.Solver
import Vive.Core.IR.Word

/-! A bounded private header overlay, not body, mode, result or generic inference.
    Only exact typed physical callers supply evidence. Source text is never edited. -/
namespace Vive.Source.PrivateTypes

open Surface

private structure Parameter where
  token : Token
  annotation : Option String
  deriving Inhabited

private structure Header where
  name : Token
  line : Nat
  params : Array Parameter
  deriving Inhabited

private structure Equality where
  helper : Nat
  parameter : Nat
  actual : Token
  type : Ty
  deriving Inhabited

private def physical (spelling : String) : Ty :=
  if spelling == "word" then .rawWord else .named spelling

private def place : Parse Token := do
  let t ← Surface.take
  unless Identifier.valid t.text (allowHyphen := true) do syntaxError t "expected a place name"
  return t

/-- Match the existing grouped input grammar, retaining missing-type tokens.
    Other header structure is validated by Logical.header below. -/
private def inputs (defaults : Frame.PlaceTypes) : Parse (Token × Array Parameter) := do
  expect "private"; expect "fn"
  let name ← peek
  let (spelling,_) ← Frame.procedureName
  unless spelling == name.text do
    syntaxError name "private type inference requires a monomorphic procedure name"
  expect "("
  let mut params := #[]
  while (← peek).text != ")" do
    let mode ← if ← accept "?" then pure "out"
      else if Identifier.valid (← peekAt 1).text && ["edit","take","val"].contains (← peek).text then
        pure (← Surface.take).text else pure ""
    let mut names := #[← place]
    while ![":",",",")"].contains (← peek).text do names := names.push (← place)
    let annotation ← if ← accept ":" then some <$> Frame.parseWord [",",")"] else pure none
    for token in names do
      let ty := annotation <|> defaults.lookup token.text
      if ty.isNone && ["out","take"].contains mode then
        syntaxError token "result and custody parameter types must remain explicit"
      params := params.push ⟨token,ty⟩
    unless ← accept "," do break
  expect ")"
  return (name,params)

private def selected (path text : String) (line : Nat) (signatures : Frame.Logical.Signatures)
    (defaults : Frame.PlaceTypes) : Except String (Option Header) := do
  -- Existing annotations, defaults and inherited signatures remain authoritative.
  match Frame.Logical.header path (some path) line text signatures defaults with
  | .ok _ => return none
  | .error _ => pure ()
  let tokens ← lexFrame path text line
  -- Named frames and signature-backed declarations remain the ordinary parser's job.
  if tokens[3]?.any (fun t => [":","%"].contains t.text) || tokens[4]?.any (·.text == "%") then
    return none
  let ((name,params),_) ← Pass.finish (inputs defaults) {path,tokens}
  unless params.any (·.annotation.isNone) do return none
  let mut temporary := defaults
  for p in params do
    if p.annotation.isNone then temporary := {temporary with named := temporary.named.insert p.token.text "word"}
  -- These placeholders only expose the authored frame, including explicit results.
  -- The corresponding solver cells below remain unbound until caller evidence.
  let checked ← Frame.Logical.header path (some path) line text signatures temporary
  unless checked.expression.isEmpty do
    failAt path name.toSite "S_UNSUPPORTED" "inferred private helpers require a separate call-free body"
  let mut all := params
  let names := Std.HashSet.ofList (params.toList.map (·.token.text))
  for f in checked.declaration.procedure.get!.frame.formals do
    unless names.contains f.name do
      let token := (tokens.find? (·.text == f.name)).getD name
      all := all.push ⟨token,f.type⟩
  return some ⟨name,line,all⟩

private def logical (words : List String) : Bool :=
  words.head? == some "fn" || words.take 2 == ["private","fn"] || words.take 2 == ["policy","fn"]

private def top (text : String) : Bool := !text.isEmpty && !text.front.isWhitespace

private def headers (path source : String) : Except String (Array Header × Std.HashSet String × Std.HashSet String) := do
  let mut out := #[]
  let mut names := {}
  let mut ambiguous := {}
  let mut defaults : Frame.PlaceTypes := {}
  let mut signatures : Frame.Logical.Signatures := {}
  for (text,index) in (source.splitOn "\n").zipIdx do
    unless top text do continue
    let words := Source.tokens text
    if words.isEmpty then continue
    let line := index+1
    let raw := if ["private","policy"].contains words.head! then words.drop 1 else words
    if ["fn","proc"].contains (raw.head!) then
      if let some name := raw[1]? then
        let bare := ((name.splitOn "<").head!.splitOn ":").head!
        let bare := Frame.symbolText ((Site.atPosition line 1).token bare)
        if names.contains bare then ambiguous := ambiguous.insert bare
        names := names.insert bare
    if words.head? == some "places" || words.head? == some "places:" then
      defaults ← Frame.Logical.placeTypes path line text defaults
    else if words.head? == some "signature" then
      let (name,sig) ← Frame.Logical.signature path line text defaults
      signatures := signatures.insert name sig
    else if words.take 2 == ["private","fn"] then
      if let some h ← selected path text line signatures defaults then out := out.push h
  return (out,names,ambiguous)

private def readCall : Parse (Token × Array Token) := do
  expect "call"
  let target ← place
  let mut actuals := #[]
  while (← peek).text != "->" do actuals := actuals.push (← place)
  expect "->"; discard place; discard place; expect "<eof>"
  return (target,actuals)

/-- Seed only explicit standalone typed places. Unannotated places contribute no
    evidence; their use as an actual refuses at that actual's original token. -/
private def seed (path text : String) (line : Nat) (frame : Signature)
    (known : Std.HashMap String Ty) : Except String (Std.HashMap String Ty) := do
  let tokens ← lexFrame path text line
  let mut sites : Std.HashMap String Token := {}
  for i in [:tokens.size-1] do
    if tokens[i+1]!.text == ":" ||
        (tokens[i+1]!.text == "?" && tokens[i+2]?.any (·.text == ":")) then
      sites := sites.insert tokens[i]!.text tokens[i]!
  let mut out := known
  for f in frame.formals do
    let some ty := f.type | continue
    let some site := sites[f.name]? | continue
    if out.contains f.name then failAt path site.toSite "S_DUPLICATE" "duplicate explicit caller place"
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
  let empty : Signature := {entry := [],ok := ⟨true,[]⟩,err := ⟨true,[]⟩}
  let ((_,words),_) ← Pass.finish Frame.operationHead
    {cursor := {path,tokens,pos := start},signature := empty,file := some path}
  unless words.length == 4 && words.head? == some head do
    failAt path token.toSite "S_UNSUPPORTED" "expected a direct scalar word primitive"

private def callFree (path text : String) (line : Nat) (names : Std.HashSet String) : Except String Unit := do
  let tokens ← lexFrame path text line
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

private def constraints (path source : String) (hs : Array Header) (names : Std.HashSet String) : Except String (Array Equality) := do
  let mut byName : Std.HashMap String Nat := {}
  let mut byLine : Std.HashMap Nat Nat := {}
  for i in [:hs.size] do
    let h := hs[i]!
    if byName.contains h.name.text then failAt path h.name.toSite "S_DUPLICATE" "ambiguous private helper name"
    byName := byName.insert h.name.text i
    byLine := byLine.insert h.line i
  let mut helper : Option Nat := none
  let mut caller := false
  let mut known : Std.HashMap String Ty := {}
  let mut out := #[]
  for (text,index) in (source.splitOn "\n").zipIdx do
    let words := Source.tokens text
    if words.isEmpty then continue
    let line := index+1
    let raw := if ["private","policy","pub"].contains words.head! then words.drop 1 else words
    if top text && (["import","include"].contains words.head! || raw.head?.any (["extern","foreign"].contains ·)) then
      let ts ← lexFrame path text line
      failAt path ts[0]!.toSite "S_UNSUPPORTED" "private type inference requires local call metadata without imports or foreign declarations"
    if top text && logical words then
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
    if helper.isSome then
      if top text then helper := none
      else callFree path text line names
    if caller && words.head? == some "locals" then
      let frame ← Signature.parse (["in"] ++ words.drop 1 ++ ["ok","=","err","="])
      known ← seed path text line frame known
    -- Inspect selected-name occurrences, including unsupported logical/forwarded
    -- uses, so one supported call cannot hide a second ambiguous call shape.
    let tokens ← lexFrame path text line
    let some occurrence := tokens.find? (fun t => byName.contains (Frame.symbolText t)) | continue
    unless caller && words.head? == some "call" do
      failAt path occurrence.toSite "S_UNSUPPORTED" "inferred helper requires a direct positional physical caller"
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
      out := out.push ⟨which,i,actual,ty⟩
  return out

/-- Infer only missing private monomorphic word input types. The returned map is
    per original header line and contains only named entries, never a default.
    Apply it to both header passes; leave body defaults and source bytes intact.
    Call-free helpers and direct physical calls are the complete initial profile.
    Imports/foreign declarations, inline bodies, nested/compound operations and
    parenthesized control heads require explicit private types in this profile. -/
def infer (path source : String) : Except String (Std.HashMap Nat Frame.PlaceTypes) := do
  let (hs,names,ambiguous) ← headers path source
  if hs.isEmpty then return {}
  for h in hs do
    if ambiguous.contains h.name.text then
      failAt path h.name.toSite "S_DUPLICATE" "ambiguous private helper name"
  let equalities ← constraints path source hs names
  let solve : Elaboration.Solve (Std.HashMap Nat Frame.PlaceTypes) := do
    let mut cells : Array (Array Elaboration.Var) := #[]
    for h in hs do
      cells := cells.push (← h.params.mapM fun p => Elaboration.fresh (p.annotation.map physical))
    for eq in equalities do
      let ground ← Elaboration.fresh (some eq.type)
      Elaboration.unify eq.actual.toSite cells[eq.helper]![eq.parameter]! ground
    let mut result := {}
    for j in [:hs.size] do
      let h := hs[j]!
      let mut overlay : Frame.PlaceTypes := {}
      for i in [:h.params.size] do
        let p := h.params[i]!
        if p.annotation.isSome then continue
        let ty ← Elaboration.known p.token.toSite cells[j]![i]! "unresolved private type hole; annotate explicitly"
        unless ty == .rawWord do
          Elaboration.atSite p.token.toSite "S_UNSUPPORTED" "only exact physical word input types can be inferred"
        overlay := {overlay with named := overlay.named.insert p.token.text "word"}
      result := result.insert h.line overlay
    return result
  return (← Pass.finish solve {env := {},path}).1

end Vive.Source.PrivateTypes
