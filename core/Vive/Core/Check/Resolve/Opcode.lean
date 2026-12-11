-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Syntax
import Vive.Source.StorageOps
import Vive.Std.Primitives
import Vive.Core.Check.Integer
import Vive.Core.Check.Resolve.Storage
import Vive.Core.Check.Resolve.Word
import Vive.Core.Check.Resolve.Scalar
import Vive.Core.Check.Resolve.Generated
import Vive.Core.Check.Resolve.Data
import Vive.Core.Check.Resolve.Bytes
import Vive.Core.Check.Resolve.References
import Vive.Core.Check.Resolve.Arrays

/-! Bind a physical instruction to the slots in its procedure. -/
namespace Vive.Core.Check

/-- Resolve operands in the section selected by the physical grammar.
    Synthetic loan and synchronization operations have no source verb. -/
@[inline] def resolveOrdinaryOp (p : Program) (d : OperandScope) (words : List String) : Result Op :=
  match Vive.Source.StorageOp.group? (words.headD "") with
  | some .word => resolvePrimitiveWord d words
  | some .byte => resolveByteOp d words
  | some .array => resolveArrayOp p d words
  | some .reference => resolveReferenceOp p d words
  | some .buffer => resolveCompactOp p.records d words
  | some .slot => resolveStorageOp p.records d words
  | some .data => resolveDataOp p d words
  | none => resolveGeneratedOp p.records d words
  | _ => malformedInstruction words

def resolveOp (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  match Vive.Source.StorageOp.group? (words.headD ""), words with
  | some .integer, name :: target :: args =>
    let some fn := IntFn.parse? name | malformedInstruction words
    resolveInteger d fn target args
  | some .lane, name :: target :: args =>
    let some op := IR.LaneOp.parse? name | malformedInstruction words
    resolveLane d target op args
  | some .float, name :: target :: args => resolveScalar d name target args
  | none, name :: args =>
    -- An unknown floating opcode still gets a scalar diagnostic.
    if let target :: rest := args then
      if name.startsWith "fp." then return ← resolveScalar d name target rest
    if name.contains '.' && (Vive.Std.Library.resolve (name.splitOn ".").head!).isOk then
      return .protocol (← Vive.Std.Primitives.lower d.decl.imports (d.decl.slots.map (·.name)) words)
    if ["save","restore","copy","views","cleanup"].contains name then
      return .bank (← Frontend.bankOperation (d.decl.slots.map (·.name)) words)
    resolveOrdinaryOp p d words
  | _, _ => resolveOrdinaryOp p d words

end Vive.Core.Check
