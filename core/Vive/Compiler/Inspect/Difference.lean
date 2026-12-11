-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Frame
import Vive.Compiler.Correspondence.ProviderEquality
import Vive.Source.Syntax

/-! Compare checked instruction streams and the storage contract they share.
    Line trials and package edits use the same equivalence test. -/
namespace Vive.Compiler.Inspect

deriving instance DecidableEq for Source.Line, Source.Formal, Source.Field, Source.Exit,
  Source.LogicalCall, Source.Signature, Source.Procedure, Source.Declaration, Source.Module

def changedWord : List String → List String → String
  | [], [] => "different bindings"
  | x :: xs, y :: ys =>
    if x == y then changedWord xs ys else s!"'{x}' became '{y}'"
  | x :: _, [] => s!"removed '{x}'"
  | [], y :: _ => s!"added '{y}'"

/-- Isolation, effect limits and fork grants survive admission on the
    declaration. Removing one need not change the executable opcode. -/
private def requirements (row : Core.Line) :=
  (row.isolatedCall,row.effectLimit,row.totalFork,row.grantCut,row.tailCall)

def codeDifference? (a b : Core.Proc) (x y : Array Core.Instr) (renamed := false) : Option String := Id.run do
  for i in [:min a.body.size b.body.size] do
    let old := a.body[i]!
    let new := b.body[i]!
    if decide (requirements old ≠ requirements new) then
      return some s!"The call or task requirements changed at PC {i}."
    if !renamed && old.words != new.words then
      return some s!"Instruction at PC {i} changed ({changedWord old.words new.words})."
  if a.body.size != b.body.size then return some "The instruction count changed."
  unless decide (Correspondence.Link.SameFrame a b) do return some "The storage contract changed."
  unless decide (x = y) do return some "The checked instructions or their successors changed."
  return none

end Vive.Compiler.Inspect
