-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Word
import Vive.Surface.Frame.Logical
import Vive.Surface.Frame.Operations
import Vive.Surface.Elaboration.Solver
import Vive.Core.IR.Word

/-! A bounded private header overlay, not body, mode, result or generic inference.
    Only exact header annotations and typed physical callers supply ground evidence. Source text is never edited. -/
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
  inputs : Array Nat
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
    (defaults : Frame.PlaceTypes) (collectTyped : Bool) : Except String (Option Header) := do
  -- Valid declarations outside the grouped monomorphic profile retain their
  -- ordinary path. Typed eligible nodes are kept as possible graph anchors.
  let ordinary := Frame.Logical.header path (some path) line text signatures defaults
  if ordinary.isOk && !collectTyped then return none
  let tokens ← lexFrame path text line
  if tokens[3]?.any (fun t => [":","%"].contains t.text) || tokens[4]?.any (·.text == "%") then
    return none
  let parsed := Pass.finish (inputs defaults) {path,tokens}
  if ordinary.isOk && !parsed.isOk then return none
  let ((name,params),_) ← parsed
  let holes := params.any (·.annotation.isNone)
  if !holes && !collectTyped then return none
  let mut temporary := defaults
  for p in params do
    if p.annotation.isNone then temporary := {temporary with named := temporary.named.insert p.token.text "word"}
  -- Placeholders expose only the authored frame; missing solver cells stay open.
  let checked ← match ordinary with
    | .ok h => pure h
    | .error _ => Frame.Logical.header path (some path) line text signatures temporary
  unless checked.expression.isEmpty do
    if !holes then return none
    failAt path name.toSite "S_UNSUPPORTED" "inferred private helpers require a separate body"
  let mut all := params
  let names := Std.HashSet.ofList (params.toList.map (·.token.text))
  for f in checked.declaration.procedure.get!.frame.formals do
    unless names.contains f.name do
      let token := (tokens.find? (·.text == f.name)).getD name
      all := all.push ⟨token,f.type⟩
  let mut live := #[]
  for input in checked.inputs do
    let some i := all.findIdx? (·.token.text == input.name) |
      failAt path name.toSite "S_SIGNATURE" "logical input is absent from its authored frame"
    live := live.push i
  return some ⟨name,line,all,live⟩

private def logical (words : List String) : Bool :=
  words.head? == some "fn" || words.take 2 == ["private","fn"] || words.take 2 == ["policy","fn"]

private def top (text : String) : Bool := !text.isEmpty && !text.front.isWhitespace

private def headers (path source : String) (collectTyped := false) :
    Except String (Array Header × Std.HashSet String × Std.HashSet String) := do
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
      if let some h ← selected path text line signatures defaults collectTyped then out := out.push h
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

/-- Close the local component around holes in both directions. This pass only
    discovers candidate edges; each participating call is parsed and checked below.
    Unrelated typed private declarations are not subjected to this profile. -/
private def graph (path source : String) (hs : Array Header)
    (byName : Std.HashMap String Nat) (byLine : Std.HashMap Nat Nat) :
    Except String (Std.HashSet Nat) := do
  let mut helper : Option Nat := none
  let mut outgoing : Array (Array Nat) := Array.replicate hs.size #[]
  let mut adjacent : Array (Array Nat) := Array.replicate hs.size #[]
  for (text,index) in (source.splitOn "\n").zipIdx do
    let words := Source.tokens text
    if words.isEmpty then continue
    if top text then
      helper := byLine[index+1]?
      continue
    let some caller := helper | continue
    let tokens ← lexFrame path text (index+1)
    for i in [:tokens.size-1] do
      let some callee := byName[Frame.symbolText tokens[i]!]? | continue
      if tokens[i+1]!.text == "(" || (i == 1 && tokens[0]!.text == "call") then
        outgoing := outgoing.modify caller (·.push callee)
        adjacent := adjacent.modify caller (·.push callee)
        adjacent := adjacent.modify callee (·.push caller)
  let mut active : Std.HashSet Nat := {}
  let mut reachable : Array Nat := #[]
  for i in [:hs.size] do
    if hs[i]!.params.any (·.annotation.isNone) then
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
  -- Finite adjacency worklists visit each node/edge a constant number of times.
  -- Their bounds are source declarations/call occurrences, not a new hard cap.
  let mut degree : Array Nat := Array.replicate hs.size 0
  for caller in reachable do
    for callee in outgoing[caller]! do
      degree := degree.modify callee (·+1)
  let mut queue : Array Nat := #[]
  for i in reachable do
    if degree[i]! == 0 then queue := queue.push i
  pos := 0
  while pos < queue.size do
    let caller := queue[pos]!
    pos := pos+1
    for callee in outgoing[caller]! do
      degree := degree.modify callee (·-1)
      if degree[callee]! == 0 then queue := queue.push callee
  unless queue.size == active.size do
    for i in [:hs.size] do
      if active.contains i && degree[i]! != 0 then
        failAt path hs[i]!.name.toSite "S_UNSUPPORTED" "inferred private call graphs must be acyclic"
  return active

private def directCall (path : String) (tokens : Array Token) : Except String (Token × Array Token) := do
  let parse : Parse Expr := do
    let e ← Surface.expression
    expect "<eof>"
    return e
  let (expression,_) ← Pass.finish parse {path,tokens,logicalFrame := true}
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

private def constraints (path source : String) (hs : Array Header) (names : Std.HashSet String)
    (byName : Std.HashMap String Nat) (byLine : Std.HashMap Nat Nat)
    (active : Std.HashSet Nat) : Except String (Array Equality) := do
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
          unless actuals.size == h.inputs.size do
            failAt path target.toSite "S_SIGNATURE" "private helper call arity differs from its authored inputs"
          for i in [:actuals.size] do
            let actual := actuals[i]!
            let some parameter := hs[from_]!.params.findIdx? (·.token.text == actual.text) |
              failAt path actual.toSite "S_INFERENCE" "private graph actual requires an authored formal place"
            out := out.push ⟨which,h.inputs[i]!,actual,.formal from_ parameter⟩
          continue
        callFree path text line names
        continue
    if caller && words.head? == some "locals" then
      let frame ← Signature.parse (["in"] ++ words.drop 1 ++ ["ok","=","err","="])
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
    Local acyclic direct helper calls unify exact formal cells; explicit typed
    headers and physical callers supply grounds. Bodies never choose defaults.
    Imports/foreign declarations, inline bodies, nested/compound operations and
    parenthesized control heads require explicit private types in this profile. -/
def infer (path source : String) : Except String (Std.HashMap Nat Frame.PlaceTypes) := do
  -- Preserve the original typed/default fast path. Only a file with actual
  -- holes needs the second collection of possible typed component anchors.
  let (holes,_,_) ← headers path source
  if holes.isEmpty then return {}
  let (hs,names,ambiguous) ← headers path source true
  let mut byName : Std.HashMap String Nat := {}
  let mut byLine : Std.HashMap Nat Nat := {}
  for i in [:hs.size] do
    byName := byName.insert hs[i]!.name.text i
    byLine := byLine.insert hs[i]!.line i
  let active ← graph path source hs byName byLine
  for i in [:hs.size] do
    let h := hs[i]!
    if active.contains i && ambiguous.contains h.name.text then
      failAt path h.name.toSite "S_DUPLICATE" "ambiguous private helper name"
  let equalities ← constraints path source hs names byName byLine active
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
