-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Selectors
import Vive.Surface.Frame.Family.Cells
import Vive.Surface.Frame.Logical.Calls

namespace Vive.Surface.Frame
open Logical.Layout

/-- Contexts a statement fragment can borrow from its caller or supply
    to a caller block. Actual operand rows belong to the checked use. -/
inductive TemplateEffect where
  | exit (keyword : String)
  | loop (action : String)
  | label (formal : String) (defines : Bool)
  | yield (refusal : Bool)
  | body (worker loop retry edit value : Bool)
  | block (effect : TemplateEffect)
  deriving BEq, Inhabited

private structure Context where
  worker : Bool := false
  loop : Bool := false
  retry : Bool := false
  edit : Bool := false
  value : Bool := false
  arms : RowKind := .statement
  supplied : Bool := false

private def Context.inside (s : Context) (ts : Array Token) : Context :=
  let head := ts[0]!.text
  let inner := {s with arms := .statement}
  if head == "static" then s
  else if head == "expand" then {inner with supplied := true}
  else if head matches "for" | "repeat" | "while" then {inner with loop := true}
  else if head == "retry" then {inner with retry := true}
  else if head == "edit" && ts.any (·.text == "as") then
    {worker := s.worker,edit := true,supplied := s.supplied}
  else if head == "match" then {s with arms := .arm}
  else if Line.valueHeader ts then {s with arms := .valueArm,value := true}
  else if head == "using" && !Line.storedHeader ts then inner
  else if (ts.findIdx? (·.text == ":=")).any (fun i => Line.functionBody ts (i+1) true) then
    {worker := true,supplied := s.supplied}
  else inner

private def label? (inputs : Array String) (t : Token) (defines : Bool) :=
  (inputs.find? (· == Family.roleKey t.text)).map (TemplateEffect.label · defines)

private def Context.effect? (s : Context) (inputs : Array String) (ts : Array Token) (i : Nat) :
    Option TemplateEffect := do
  let t ← ts[i]?
  let next := ts[i+1]?
  if t.text == ".." && next.any (fun n => n.text == "body" && n.column == t.endColumn) then
    return .body s.worker s.loop s.retry s.edit s.value
  guard (!s.worker)
  if next.any (·.text == ":") && i+2 == ts.size then return ← label? inputs t true
  guard (!next.any (fun n => Line.destination n.text))
  match t.text with
  | "return" | "fail" => return .exit t.text
  | "break" | "continue" =>
    guard (!s.loop && !s.edit && next.all (·.text == ";"))
    return .loop t.text
  | "yield" =>
    guard (!s.value && !s.edit)
    return .yield (next.any (·.text == "fail"))
  | "goto" | "jump" => return ← label? inputs (← next) false
  | _ => none

private def edges := ["else","->","or"]
private def commands := Std.HashSet.ofList ("jump" :: "branch" :: edges ++ Line.transfers)

/-- Branch targets follow the final operands. An arrow inside a
    lexical worker heading is followed by its result types or body. -/
private def Context.continuation (s : Context) (inputs : Array String) (ts : Array Token) :
    List TemplateEffect := Id.run do
  let op := ts[0]?.elim "" Token.text
  if op == "match" || (op == "case" && !Line.word ts 1 "(") then
    let words := ts.toList.map (·.text)
    return ts.toList.zipIdx.filterMap fun (t,i) =>
      if Source.operandRole words i == .label then label? inputs t false else none
  let indexed := op matches "dispatch" | "taildispatch" | "fork" | "parallel"
  let ts := if indexed || op == "branch" then ts else Logical.placeCalls ts
  let edge? := if indexed then ts.findIdx? (·.text == "->")
    else if op == "branch" then some 0
    -- A tag inside case(...) can itself be a word such as 'if'.
    else if op == "case" then Line.firstIndex? ts (fun i t => edges.contains t.text && Line.word ts (i-1) ")") 1
    else Logical.Conditional.boundary ts edges
  let some i := edge? | return []
  if ts[i]!.text == "or" then
    return if !s.retry && Line.word ts (i+1) "retry" then [.loop "retry"] else []
  let mut labels := []
  for t in ts[i+1:] do
    if t.text == ";" then break
    if t.text == "," then continue
    unless Identifier.valid (Family.roleKey t.text) true do return []
    if let some label := label? inputs t false then labels := label :: labels
  return labels.reverse

/-- Use the same statement boundaries as lowering. A lexical requirement
    appears once, even if several branches require the same context. -/
def templateEffects (inputs : Array String) (rows : Array (Array Token)) : Array TemplateEffect := Id.run do
  let mut scopes : List (Nat × Context) := []
  let mut effects := #[]
  for j in [:rows.size] do
    let raw := rows[j]!
    let margin := raw[0]!.column
    let opens := rows[j+1]?.any (fun ts => ts[0]!.column > margin)
    scopes := scopes.dropWhile (·.1 >= margin)
    let scope := (scopes.head?.map Prod.snd).getD {}
    let reads :=
      if raw[0]!.text == ".." then true
      else if scope.worker then false
      else if raw[raw.size-2]!.text == ":" then true
      else if raw[0]!.text.front == '{' && (Line.word raw 3 ":" || Line.word raw 1 ":") then true
      -- In a binding, control can leave through the refusal handler.
      else if Line.destination raw[1]!.text then raw.any (fun t => t.text matches "or" | ";") 2
      else raw.any (fun t => commands.contains t.text) (if raw[0]!.text == "else" then 1 else 0)
    if !opens && !reads then continue
    let ts := raw.pop
    if opens then scopes := (margin,scope.inside ts) :: scopes
    unless reads do continue
    let .ok em := emit "" ts opens scope.arms | continue
    let words := em.tokens
    -- Core allows an instruction on the line that defines a supplied label.
    let labeled := words.size > 2 && Line.word words 1 ":" && Family.inBraces words[0]!.text &&
      !words.any (·.text == ":=") 2
    let branches := !opens && !scope.worker &&
      (Line.word words (if labeled then 2 else 0) "branch" || ts.any (fun t => edges.contains t.text) 1)
    for i in [:words.size] do
      unless i == 0 || (labeled && i == 2) || words[i-1]!.text matches "<indent>" | ";" do continue
      let k := if Line.word words i "on" then i+2 else i
      let first := if labeled && i == 0 then label? inputs words[0]! true else scope.effect? inputs words k
      let found := match first with
        | some effect => [effect]
        | none => if branches then scope.continuation inputs (words.extract k words.size) else []
      for effect in found do
        let effect := if scope.supplied then .block effect else effect
        unless effects.contains effect do effects := effects.push effect
  return effects

end Vive.Surface.Frame
