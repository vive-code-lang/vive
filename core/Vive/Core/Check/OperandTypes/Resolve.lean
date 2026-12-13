-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Floating
import Vive.Core.Check.OperandTypes.Integer
import Vive.Core.Check.OperandTypes.Ordinary
import Vive.Core.Check.OperandTypes.Reached

/-! Operand numbers and types produced by the source dispatcher. -/
namespace Vive.Core.Check.OperandScope
open Result

private theorem standard {g : Typing.Env} {names : List String} (width : names.length = g.slots.size) :
    Ensures (Resolved g) (do return .protocol (← Vive.Std.Primitives.lower imports names words)) :=
  through protocol fun _ indices => (ensures_pure _).mpr (.inr (show ProtocolIndices _ _ from width ▸ indices))

private theorem backing {g : Typing.Env} {names : List String} (width : names.length = g.slots.size) :
    Ensures (Resolved g) (do return .bank (← Frontend.bankOperation names words)) :=
  through bank fun _ indices => (ensures_pure _).mpr (.inr (show BankIndices _ _ from width ▸ indices))

theorem Matched.resolve (m : Matched d g) (tickets : RootNames d g) (width : d.decl.slots.length = g.slots.size)
    (origin : d.decl.layoutSite = g.caller.layoutSite) (lookup : SameLookup p.records g.records) :
    Ensures (Resolved g) (resolveOp p d words) := by
  have size : (d.decl.slots.map (·.name)).length = g.slots.size := by simp [width]
  unfold resolveOp
  repeat' first
    | simp only [pure_bind,bind_pure,present m.typedIntegers,present m.typedFloats,present m.lane,present m.scalars,standard size,backing size,
        m.ordinary tickets origin lookup]
    | split
    | exact ensures_throw _

/-- Primitive operand types follow from successful lexical resolution
    and a single actual arrival at the source flow checker. -/
theorem Matched.checked (m : Matched d g) (tickets : RootNames d g) (width : d.decl.slots.length = g.slots.size)
    (origin : d.decl.layoutSite = g.caller.layoutSite) (lookup : SameLookup p.records g.records)
    (ok : resolveOp p d words = .ok op) {c : TransferScope} (ty : ∀ i, (c.slot i).ty = g.ty i)
    (args : c.decl.args.length = g.caller.args.length) (ran : transfer c pc held s op = .ok result) : Typing.HasOperands g op := by
  have source := m.resolve (words := words) tickets width origin lookup
  unfold Ensures at source
  exact (source op ok).check ty args ran

end Vive.Core.Check.OperandScope
