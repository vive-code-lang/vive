-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.SourceScope

namespace Vive.Core.Check

/-- A propagation marker occupies the complete continuation. A call
    retains its parsed edge separately from its operand names. -/
def propagationSuffix : Vive.Source.Instruction → Bool
  | .invoke call => (call.edge matches .propagate)
  | .supplied call => call.suffix == ["?"]
  | .text words => words.dropWhile (fun w => !["->","else","?"].contains w) == ["?"]

/-- An operation can use a refusal suffix. Direct control instructions
    carry their complete set of operands, including any named targets. -/
def refusalRequest (line : Line) :=
  match line.words with
  | "return" :: _ | "fault" :: _ | "jump" :: _ | "branch" :: _ => false
  | _ => propagationSuffix line.content

/-- A standalone final `?` branches to an ordinary refusal. Share one return
    block, including an existing source `return err` when one is present. -/
def expandRefusals (d : Proc) : Proc := Id.run do
  let some first := d.body.find? refusalRequest | return d
  let target := d.body.findIdx? (·.words == ["return", "err"])
  let body := d.body.map fun line => if refusalRequest line then
    { line with content := line.words.dropLast ++ ["else", refusalLabel] } else line
  return { d with
    labels := (refusalLabel, target.getD d.body.size) :: d.labels
    body := if target.isSome then body else body.push { location := first.location, content := ["return", "err"] } }

def Continuation.success? : Continuation → Option String
  | .target dest | .branch dest _ => some dest
  | _ => none

def Continuation.insertOnSuccess : Continuation → Continuation
  | .target dest | .branch _ dest => .otherwise dest
  | edge => edge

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
