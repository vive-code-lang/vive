-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Tokens
import Vive.Source.Procedure
import Vive.Source.Selectors
import Vive.Surface.Frame.Origins

/-! A raw worker's operands share a row with contract and instruction
    markers. The producer keeps its markers when binding a name, and
    the reader checks their origin after the operands arrive. -/
namespace Vive.Source.Rows.Physical

inductive Part where
  | operand | keyword | opcode | slot | name

structure Plan where
  words : List String
  part : Nat → String → Part

/-- The foreign target precedes its signature. Between them, the
    callback, effect and ABI clauses each pair a marker with an operand. -/
private def foreignStart (words : List String) (first : Nat) :=
  let clauses := first + 2 + (words[words.idxOf "extern" + 1]? == some "region").toNat
  let (_,rest) := ForeignBinding.readCallback (words.drop clauses)
  let (_,rest) := ForeignBinding.readEffect rest
  let (_,rest) := ForeignBinding.readABI rest
  (clauses,words.length - rest.length)

/-- Locate the boundaries that the slot reader consumes. The same name
    can appear again in the slot list or in an exit mask. -/
def contract (raw : List String) : Plan :=
  let words := if raw.contains "(" then raw.flatMap Signature.groupWords else raw
  let first := (words.findIdx fun w => w == "proc" || w == "method") + 2
  let foreign := words[0]? == some "extern" || words[1]? == some "extern"
  let (clauses,start) := if foreign then foreignStart words first
    else (first,first + ((words.drop first).takeWhile (["cold","deadlock_free"].contains ·)).length)
  let typed := words[start]? == some "("
  let ok := if typed then start + (words.drop start).idxOf ")" + 1 else start + (words.drop start).idxOf "ok"
  let err := ok + 1 + (words.drop (ok+1)).idxOf "err"
  ⟨words,fun i word =>
    if i+1 == first then .name
    else if foreign && first < i && i < start && (i < clauses || (i - clauses) % 2 == 1) then .operand
    else if i ≤ start || i == ok || i == err || ["-","=",")",",","!{spawn}","!{}"].contains word ||
        i < ok && (word == "val" || typed && (SlotMode.marker? word).isSome) then .keyword
    else .slot⟩

/-- A continuation marker is grammar. Its successors are labels.
    In a fork or dispatch `else` can be a slot, or a direct call's target. -/
def fragmentOperand (op : String) (args : List String) (targets : List Nat) :
    Nat → Option OperandRole :=
  let role := operandRole (op :: args)
  let untilEdge := fun stop i =>
    if i ≤ stop then some (role i) else if i == stop+1 then none else some .label
  match op with
  | "locals" => fun _ => some .selector
  | "stage" | "return" => fun _ => none
  | "jump" | "branch" => fun _ => some .label
  | "match" | "case" =>
    let arms := if op == "match" && args.head? == some "call" then 3 + (args.drop 2).idxOf "with" else 0
    fun i => if i ≤ arms && role i == .selector then none else some (role i)
  | "dispatch" | "taildispatch" =>
    let start := targets.getLast?.getD 0 + 1
    let stop := args.idxOf "->"
    fun i => if i == 2 || i == start then none else untilEdge stop i
  | "fork" | "parallel" => untilEdge (args.idxOf "->")
  | _ =>
    let start := if op == "inject" then 2 else targets.getLast?.getD 0
    let stop := start + ((args.drop start).takeWhile Call.argument).length
    untilEdge stop

def actual (op word : String) (role : Option OperandRole) : Part :=
  if role.isNone || word matches "?" | "->" | "=>" | "|" | "-" | "{" | "}" | "=" then .keyword
  else if op == "locals" then .slot else .operand

def instruction (words : List String) : Plan :=
  let (label,body) := statement words
  let head := label.isSome.toNat
  let op := body.headD ""
  let op := if op == "return" && (body.tail matches _ :: _ :: _) then "inject" else op
  let targets := Targets.indices (op :: body.tail)
  let roles := fragmentOperand op body.tail targets
  ⟨words,fun j word =>
    let i := j-head
    if j < head then .slot else if i == 0 then .opcode
    else actual op word (if targets.contains i then some .selector else roles i)⟩

abbrev Sites := Array Surface.Frame.RowOrigin

def requireWord (sites : Sites) (path : String) (line column : Nat) (word : String) : Except String Unit := do
  let t := (Surface.Site.atPosition line column).token word
  if sites[line-1]?.any (!·.lexical t) then
    Surface.failAt path t.toSite "S_SYNTAX" s!"write '{word}' directly here"

@[specialize] def require [Monad m] (part : Part) (take : Nat → String → m Unit) (col : Nat) (word : String) : m Unit := do
  match part with
  | .operand => return
  | .keyword => take col word
  | .opcode =>
    let head := word.takeWhile (· != '[')
    take col head
    if head != word then
      take (col + head.length) "["
      take (col + word.length - 1) "]"
  | .name =>
    unless word.contains '<' do return
    let mut pos := col
    for c in word.toList do
      if ['<',',','>'].contains c then take pos (String.singleton c)
      pos := pos + 1
  | .slot =>
    if ['@','%'].contains word.front then take col (word.take 1)
    let name := word.takeWhile (· != ':')
    let stop := col + name.length
    if name != word then take stop ":"
    if name.back == '?' then take (stop-1) "?"

abbrev readPart (part : Part) (sites : Sites) (path : String) (line col : Nat) (word : String) :=
  require part (requireWord sites path line) col word

def readContract (sites : Sites) (path : String) (r : Row) (words : List String) : Except String Unit := do
  if sites.isEmpty then return
  let grouped := r.slice.contains '\n'
  let stop := if grouped then r.slice.bsize else (sites[r.number-1]?.map (fun row => Surface.Frame.Replacement.stop row.changes)).getD 0
  if stop == 0 then return
  let plan := contract words
  foldWords r plan.words grouped () fun _ i line col word => do
    if col ≤ stop then readPart (plan.part i word) sites path line col word

end Vive.Source.Rows.Physical
