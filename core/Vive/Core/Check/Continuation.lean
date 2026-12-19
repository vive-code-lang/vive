-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.SourceScope
import Vive.Source.Call

namespace Vive.Core.Check

/-- A propagation marker occupies the complete continuation. A call
    retains its parsed edge separately from its operand names. -/
def refusalRequest (line : Line) : Bool :=
  match line.content with
  | .invoke call => (call.edge matches .propagate)
  | .supplied call => call.suffix == ["?"]
  | .text words => match words with
    | "return" :: _ | "fault" :: _ | "jump" :: _ | "branch" :: _ => false
    | _ => words.dropWhile Vive.Source.Call.argument == ["?"]

/-- Redirect the edge without flattening a call's checked operands. -/
def refusalEdge : Vive.Source.Instruction → Vive.Source.Instruction
  | .invoke c => .invoke {c with edge := .otherwise refusalLabel}
  | row => .text (row.words.dropLast ++ ["else",refusalLabel])

/-- A standalone final `?` branches to an ordinary refusal. Share one return
    block, including an existing source `return err` when one is present. -/
def expandRefusals (d : Proc) : Proc := Id.run do
  let some first := d.body.find? refusalRequest | return d
  let target := d.body.findIdx? (fun line => line.content matches .text ["return","err"])
  let body := d.body.map fun line => if refusalRequest line then
    { line with content := refusalEdge line.content } else line
  return { d with
    labels := (refusalLabel, target.getD d.body.size) :: d.labels
    body := if target.isSome then body else body.push { location := first.location, content := ["return", "err"] } }

namespace Continuation

private abbrev beforeEdge (w : String) := w != "->" && w != "else"

/-- Split a primitive row at its first explicit continuation after expanding `?`. -/
abbrev split (words : List String) := words.span beforeEdge

/-- The opcode and operands re-emitted during concrete specialization. -/
abbrev operationWords (words : List String) := words.takeWhile beforeEdge

private def fallthrough : List String → Bool
  | [] => true
  | w :: rest => beforeEdge w && fallthrough rest

private theorem span_fallthrough (ws rev : List String) (ok : fallthrough ws) :
    List.span.loop beforeEdge ws rev = (rev.reverse ++ ws,[]) := by
  induction ws generalizing rev with
  | nil => simp [List.span.loop]
  | cons w ws ih =>
    rw [fallthrough,Bool.and_eq_true] at ok
    simp [List.span.loop,ok.1,ih _ ok.2]

private theorem span_prefix (ws rev : List String) :
    (List.span.loop beforeEdge ws rev).1 = rev.reverse ++ ws.takeWhile beforeEdge := by
  induction ws generalizing rev with
  | nil => simp [List.span.loop]
  | cons w ws ih => cases h : beforeEdge w <;> simp [List.span.loop,ih,h]

-- A fallthrough needs no copies of its operation words.
@[inline] private def splitShared (ws : List String) :=
  if fallthrough ws then (ws,[]) else ws.span beforeEdge

@[csimp] private theorem split_eq_shared : split = splitShared := by
  funext ws
  unfold splitShared
  split
  · exact span_fallthrough ws [] (by assumption)
  · rfl

@[inline] private def sharedOperation (ws : List String) := (split ws).1

@[csimp] private theorem operationWords_eq_shared : operationWords = sharedOperation :=
  funext fun ws => (span_prefix ws []).symm

end Continuation

def Continuation.resolve (edge : Continuation) (op : Op) (label : String → Result Nat)
    (next : Result Nat) : Result Instr := do
  match edge with
  | .next =>
    if op.canTakeFailure then throw "a fallible operation requires a failure edge"
    let n ← next; return .step op n n
  | .target dest =>
    unless op matches .call .. do throw "expected two continuations"
    let n ← label dest; return .step op n n
  | .branch yes no => return .step op (← label yes) (← label no)
  | .otherwise no =>
    if no == refusalLabel && !op.mayFail then throw "infallible operation cannot branch with '?'"
    return .step op (← next) (← label no)
  | .propagate =>
    unless op.mayFail do throw "infallible operation cannot branch with '?'"
    return .step op (← next) (← label refusalLabel)

end Vive.Core.Check
