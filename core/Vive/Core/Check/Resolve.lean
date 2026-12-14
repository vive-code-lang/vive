import Vive.Source.Call
import Vive.Core.TypeLayout
import Vive.Core.TypeSyntax
import Vive.Core.Check.Continuation
import Vive.Core.Check.SlotType
import Vive.Core.LiteralTable
import Vive.Core.Check.Resolve.Opcode

/-! Resolve a source row, including type arguments, labels and continuations. -/
namespace Vive.Core.Check

/-- A layout query keeps its lexical type argument through specialization.
    Its only physical operand is a word destination. -/
def resolveTypedOp (p : Program) (d : OperandScope) (words : List String)
    (types : Option (List Ty)) : Result Op := do
  if let [op,target,spelling] := words then
    if let some query := Vive.Source.LayoutQuery.fromOp? op then
      let _ ← TypeExpr.read (SourceSlots.operandLabel spelling)
      let some [t] := types | throw "missing layout query type"
      checkSlotType p d.decl.params t
      let size ← TypeLayout.measure p.records t query
      return .set (← d.typed target .word) (.lit size)
  resolveOp p d words

/-- Resolve the operands before assigning physical continuation PCs. -/
def resolvePrimitive (p : Program) (d : OperandScope) (line : Line) (words : List String) : Result Op :=
  match line.literalTable with
  | some table => do
    let ["table.lookup", index] := words | throw "expected an indexed literal lookup"
    table.check
    pure (.lookup (← d.typed index .word) table)
  | none => resolveTypedOp p d words line.resolvedCall

def resolveLine (p : Program) (d : OperandScope) (labels : Std.HashMap String Nat) (sourceSize pc : Nat) (line : Line)
    (call : Option (Op × Continuation)) : Result Instr := do
  let label := fun s => match labels[s]? with
    | some i => .ok i
    | none => .error s!"unknown label '{s}'"
  let next : Result Nat := if pc+1 < sourceSize then pure (pc+1) else throw "control falls off the end of the procedure"
  if let some (op,edge) := call then return ← edge.resolve op label next
  match line.words with
  | ["return", "ok"] => return .ret true
  | ["return", "err"] => return .ret false
  | ["fault"] => return .fault
  | ["branch", yes, no] => return .step .choice (← label yes) (← label no)
  | ["jump", target] => return .jump (← label target)
  | ws =>
    let (words, suffix) := Continuation.split ws
    let op ← resolvePrimitive p d line words
    (← Continuation.parse suffix).resolve op label next

end Vive.Core.Check
