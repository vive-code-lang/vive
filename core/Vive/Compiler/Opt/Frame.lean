-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Core.IR.ExitMasks
import Vive.Core.IR.Program
import Vive.Core.Syntax.CallResults
import Vive.Core.ValueInputs
import Vive.Source.LineLexer
import Vive.Surface.Frame.Operands.Argument

/-! Read and write editable blocks against the frame issued by the checker. -/
namespace Vive.Compiler.Opt
open Core Lean

structure Block where
  instruction : String
  success : Option Nat := none
  refusal : Option Nat := none
  sourceLine : Option Nat := none
  template : Option Nat := none
  deriving FromJson, ToJson, Inhabited, BEq

structure FrameSlot where
  name : String
  type : String
  entry : Bool
  success : Bool
  refusal : Bool
  origins : List String
  pairedFrom : Option (String × String) := none
  deriving FromJson, ToJson, Inhabited, BEq

structure Frame where
  name : String
  slots : List FrameSlot
  blocks : Array Block
  deriving FromJson, ToJson, Inhabited

/-- Keep the public slot order. A compiler-issued name with spaces gets an
    unambiguous, single-token alias for editing. -/
private def slotsOf (d : Proc) : List FrameSlot := Id.run do
  let slots := d.slots
  let mut prefix_ := "%"
  while slots.any (fun s => s.name.startsWith prefix_) do prefix_ := prefix_ ++ "%"
  let width := d.args.length
  return d.withExitMasks width fun yes no =>
    slots.zipIdx.map fun (s,i) =>
      let name := if s.name.contains ' ' then prefix_ ++ toString i else s.name
      let formal := i < width
      ⟨name,s.ty.spelling,formal && s.live,formal && yes s.name,formal && no s.name,s.roots,s.productRoots?⟩

private abbrev Names := Std.HashMap String String

private structure Projection where
  aliases : Names
  window : String → String := id

/-- Keep the elaborated operand names. A checked window can use an
    equivalent word home whose value differs after a block edit. On a
    flattened row the checked arity separates operands from the edge,
    even when an operand itself is named `else`. -/
private def Projection.call (names : Projection) (line : Line) (target : String) (arity : Nat) :
    Source.Invocation :=
  let source := match line.content with
    | .invoke c => c.binding
    | .supplied c => Source.Call.parse c.inputs
    | .text words => Source.Call.parse (words.drop 2)
  let args := ((source.operands.getD []).take arity).map fun arg =>
    if arg.contains '[' then names.window arg else names.aliases.getD arg arg
  let grants := if line.grantCut.isSome then source.grants else []
  ⟨target, ⟨if args.isEmpty then none else some args, grants⟩, .next⟩

private def Projection.instruction (names : Projection) (line : Line) (op : Op) : Source.Instruction :=
  match op with
  | .call target _ args _ => .invoke (names.call line target args.length)
  | _ =>
    let words := line.words.takeWhile fun w => !["->","else","?"].contains w
    match words with
    | head :: args => .text (head :: args.map fun w => names.aliases.getD w w)
    | [] => .text []

private def Projection.words (names : Projection) (line : Line) (op : Op) : List String :=
  match names.instruction line op with
  | .invoke c =>
    let verb := line.effectLimit.elim (if line.isolatedCall then "call.isolated" else "call") Effects.callSpelling
    verb :: c.target :: c.binding.words
  | ins => ins.words

private def blockOf (p : CheckedProc) (names : Projection) (pc : Nat) (ins : Instr) : Block :=
  let line := p.decl.body[pc]!
  let loc := (line.location.toSubstring.takeRightWhile (· != ':')).toNat?
  match ins with
  | .ret ok => ⟨if ok then "return ok" else "return err",none,none,loc,some pc⟩
  | .jump dst => ⟨"jump",some dst,none,loc,some pc⟩
  | .fault => ⟨"fault",none,none,loc,some pc⟩
  | .step op yes no =>
    let text := String.intercalate " " (names.words line op)
    ⟨text,some yes,if op.mayFail then some no else none,loc,some pc⟩

def Frame.ofProc (p : CheckedProc) : Frame :=
  let slots := slotsOf p.decl
  let working := ValueInputs.workingNames p.decl
  let names : Projection := {aliases := .ofList (working.zip (slots.map (·.name)))}
  ⟨p.decl.name,slots,p.code.mapIdx (blockOf p names)⟩

private def wordsOf (text : String) : Result (List String) := do
  let rows := ((text.splitOn "\n").map Source.instructionTokens).filter (!·.isEmpty)
  let [words] := rows | throw "expected one instruction"
  return words

/-- Whitespace and comments around issued tokens do not replace an operand. -/
private def Block.sameInstruction (a b : Block) : Bool :=
  if a.instruction == b.instruction then true
  else match wordsOf a.instruction, wordsOf b.instruction with
    | .ok x, .ok y => x == y
    | _, _ => false

def Frame.sameBlocks (issued saved : Frame) : Bool :=
  issued.blocks.isEqv saved.blocks fun a b =>
    a == b || ({b with instruction := a.instruction} == a && a.sameInstruction b)

/-- Inline windows retain the caller's body-visible names, including
    copies of value inputs. Standalone slots use their frame aliases. -/
private def readArgument (names working : Names) (word : String) : String :=
  if word.contains '[' then
    Id.run (Surface.Frame.mapArgument (fun n => pure (working.getD n (names.getD n n))) word)
  else names.getD word word

private def readLine (p : Proc) (names working : Names) (location : String) (words : List String) : Result Line := do
  let verb :: args := words | throw "missing instruction"
  let actual := fun w => names.getD w w
  match Source.CallMode.parse? verb with
  | none | some .tail => return {location, content := verb :: args.map actual}
  | some mode =>
    let callee :: rest := args | throw "call requires a named target"
    let effectLimit ← if mode matches .permit _ then some <$> Core.Syntax.limitFor p verb rest else pure none
    let binding := Source.Call.parse rest
    let binding := {binding with operands := binding.operands.map (List.map (readArgument names working))}
    return {location, content := .invoke ⟨callee,binding,.next⟩,
            isolatedCall := mode matches .isolated, effectLimit}

private def label (n : Nat) := s!"ir{n}"

def frameMismatch (reason : String) : String :=
  reason ++ "\nIf the declarations or compiler changed, run 'vive opt refresh OLD.vir --out NEW.vir' and reapply any block edits."

/-- Keep an issued instruction and its nonlocal edge at one PC. A new
    instruction without a refusal must pass Core's fallthrough check. -/
private def Block.lines (b : Block) (name : String) (pc : Nat) (line : Line)
    (infallible : Bool) : Result (List Line) := do
  let words := line.words
  if ["return","fault"].contains (words.headD "") && (b.success.isSome || b.refusal.isSome) then
    throw s!"{name} [{pc}]: terminal instruction has a successor"
  if words == ["jump"] && (b.success.isNone || b.refusal.isSome) then
    throw s!"{name} [{pc}]: jump needs one successor"
  match b.success,b.refusal with
  | some yes, some no =>
    if let .invoke c := line.content then
      return [{line with content := .invoke {c with edge := .branch (label yes) (label no)}}]
    let op := if words matches ["branch",_,_] then ["branch"] else words ++ ["->"]
    return [{line with content := op ++ [label yes,label no]}]
  | some yes, none =>
    let jump : Line := {location := line.location, content := ["jump",label yes]}
    if words == ["jump"] then return [jump]
    if yes == pc+1 then return [line]
    if infallible then return [{line with content := words ++ ["->",label yes,label yes]}]
    return [line,jump]
  | none, none =>
    if [["return","ok"],["return","err"],["fault"]].contains words then return [line]
    throw s!"{name} [{pc}]: missing successor"
  | none, some _ => throw "refusal requires a success edge"

def Frame.declaration (f original : Frame) (p : CheckedProc) : Result Proc := do
  unless p.decl.byteMap.isNone && p.decl.childWindows.isEmpty && p.decl.nativeLeaf.isNone && p.decl.body.all (fun l => l.grantCut.isNone && !l.totalFork) do
    throw s!"{f.name}: edit this compiler-issued frame through its linked declaration"
  let working := ValueInputs.bodyScope p.decl
  let actual := p.decl.slots.map (·.name)
  let aliases := Std.HashMap.ofList ((working.slots.map (·.name)).zip actual)
  let physical : Projection := ⟨aliases, readArgument {} aliases⟩
  let read := Std.HashMap.ofList ((original.slots.map (·.name)).zip actual)
  let edited := fun (location text : String) => do
    let line ← readLine p.decl read physical.aliases location (← wordsOf text)
    pure (line, false)
  let mut body := #[]
  let mut labels := []
  for h : pc in [:f.blocks.size] do
    let b := f.blocks[pc]
    labels := (label pc,body.size) :: labels
    for dst in b.success.toList ++ b.refusal.toList do
      unless dst < f.blocks.size do throw s!"{f.name} [{pc}]: edge outside the procedure"
    let (line,infallible) ← match b.template with
      | none => edited s!"{f.name}:{pc}" b.instruction
      | some i => do
        let some template := original.blocks[i]?
          | throw (frameMismatch s!"{f.name} [{pc}]: unknown instruction template {i}")
        unless b.sourceLine == template.sourceLine do
          let number := fun (n : Option Nat) => n.elim "none" toString
          throw (frameMismatch s!"{f.name} [{pc}]: template source line differs (saved {number b.sourceLine}, current {number template.sourceLine})")
        let old := p.decl.body[i]!
        match b.sameInstruction template, p.code[i]! with
        | true, .step op .. =>
          let line : Line := {
            location := old.location, content := physical.instruction old op,
            resolvedCall := old.resolvedCall, literalTable := old.literalTable,
            isolatedCall := old.isolatedCall, effectLimit := old.effectLimit}
          pure (line, !op.mayFail)
        | false, .step (.call name types ..) .. =>
          let (line,_) ← edited old.location b.instruction
          -- A linked private name can lie outside the source grammar.
          -- New operands keep the target only if its symbol is unchanged.
          let bound := match line.content with
            | .invoke c => c.target == name
            | _ => false
          pure ({line with resolvedCall := if bound then some types else none}, false)
        | _, _ => edited old.location b.instruction
    for item in ← b.lines f.name pc line infallible do body := body.push item
  -- The blocks already include entry copies and result publication.
  -- Keep the physical formal's role so cleanup still retains value inputs.
  let args := List.zipWith (fun (slot visible : Slot) => {slot with binding := visible.binding})
    p.decl.args working.args
  return {p.decl with args, body, labels := labels.reverse, valueInputs := [], stagedResults := []}

private def FrameSlot.agrees (issued saved : FrameSlot) : Bool :=
  if issued == saved then true else
    -- Earlier snapshots recorded the first field role. The embedded, checked
    -- declaration supplies the complete association when reading that layout.
    issued.pairedFrom.any fun (left,_) =>
      saved == {issued with origins := [left], pairedFrom := none}

def Frame.checkLayout (issued saved : Frame) : Result Unit := do
  let mismatch := fun detail => frameMismatch s!"{issued.name}: frame disagrees with its linked declaration ({detail})"
  unless saved.slots.length == issued.slots.length do
    throw (mismatch s!"{saved.slots.length} saved slots, {issued.slots.length} current slots")
  for current in issued.slots, previous in saved.slots do
    unless current.agrees previous do throw (mismatch s!"slot '{current.name}'")

end Vive.Compiler.Opt
