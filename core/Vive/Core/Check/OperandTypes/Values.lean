-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Deferred
import Vive.Core.Check.OperandTypes.Buffers
import Vive.Core.Check.OperandTypes.Places
import Vive.Core.Check.OperandTypes.Aggregates
import Vive.Core.Check.OperandTypes.Host
import Vive.Core.Check.OperandTypes.Objects

/-! Direct value and reference readers share the structural key
    operations. A synthetic loan ending needs the flow checker. -/
namespace Vive.Core.Check.OperandScope
open Result

private theorem Matched.ending (m : Matched d g) {names : List String} :
    Ensures (Resolved g) (do return .endLoans (← names.mapM d.index)) := by
  apply ensures_bind.mpr
  intro ids hit
  apply (ensures_pure _).mpr
  apply Or.inr
  intro i hi
  obtain ⟨_,_,h⟩ := mapM_produced hit hi
  exact m.bound h

private theorem checkRead {g : Typing.Env} (hi : i < g.slots.size) (hj : j < g.slots.size) (dest : g.ty i = t) (read : g.project j q = some t) :
    Typing.HasOperands g (Op.readPlace i j t q) :=
  readPlace ⟨hi,dest⟩ hj read

private theorem droppable {g : Typing.Env}
    (ok : ¬((g.ty i).isBorrowed && i < g.caller.args.length && (g.slot i).origins.isNone)) :
    Typing.Shape g (.drop i) := by
  intro yes
  simp [yes] at ok
  by_cases h : g.caller.args.length ≤ i
  · exact .inl h
  exact .inr (Option.isSome_iff_ne_none.mpr (ok (Nat.lt_of_not_ge h)))

theorem Matched.keyOp (m : Matched d g) :
    Ensures (Typing.HasOperands g) (resolveKeyOp p d words) := by
  opcodeCases resolveKeyOp
  case fallback => exact ensures_throw _
  all_goals try simp +decide only [if_true,if_false]
  all_goals operandsOf m
  all_goals try simp_all only [beq_iff_eq]
  all_goals directOperands

theorem Matched.references (m : Matched d g) (origin : d.decl.layoutSite = g.caller.layoutSite)
    (lookup : SameLookup p.records g.records) :
    Ensures (Typing.HasOperands g) (resolveReferenceOp p d words) := by
  opcodeCases resolveReferenceOp
  case fallback => exact m.keyOp
  case borrow_place | read_place | ref_local | ref_field | ref_u8 | ref_word =>
    try simp +decide only [if_true,if_false]
    operandsOf m
      (FieldProjection.field => apply through (field lookup origin); rintro ⟨_,_⟩ _)
      (FieldProjection.resolve => apply through (Matched.route m lookup origin); rintro ⟨_,_⟩ h; specialize h (by assumption))
    all_goals first
      | (apply property <;> assumption)
      | (operandShape; exact ⟨by assumption, by rw [Typing.Env.record, ← lookup, ← show d.decl.origin = g.caller.origin from congrArg LayoutSite.file origin]; assumption⟩)
      | apply checkRead
      | (operandShape; apply access)
      | (operandShape; assumption)
    all_goals try assumption
    all_goals try rfl
    all_goals try (apply dereference <;> assumption)
    all_goals try (apply direct; assumption)
    all_goals try (apply member <;> assumption)
    all_goals repeat' first | assumption | rfl | constructor
  all_goals operandsOf m (Check.bufferElem => apply through m.bufferElem; intro _ _)
  all_goals directOperands

theorem Matched.data (m : Matched d g) (origin : d.decl.layoutSite = g.caller.layoutSite)
    (lookup : SameLookup p.records g.records) :
    Ensures (Resolved g) (resolveDataOp p d words) := by
  opcodeCases resolveDataOp
  case fallback => exact present m.keyOp
  case pack | unpack =>
    unfold Ensures; exact fun _ hit => .inl (m.product lookup origin hit)
  case inject | «case» =>
    unfold Ensures; exact fun _ hit => .inl (m.variant lookup origin hit)
  case end_loans => exact m.ending
  case field => exact through (m.hostField lookup) fun op ok => (ensures_pure _).mpr (.inl ok)
  case dup =>
    operandsOf m
    all_goals apply Or.inl
    all_goals apply checkRead
    all_goals first | assumption | rfl | (apply duplicate <;> first | assumption | simp_all)
  case drop =>
    operandsOf m
    apply Or.inl
    operandShape
    apply droppable
    assumption
  all_goals operandsOf m (HostView.slice => apply through m.hostSlice; rintro ⟨_,_⟩ ⟨_,_⟩)
  all_goals apply Or.inl
  all_goals directOperands
  all_goals rw [← ObjectShape.elementLoan_lookup lookup]; assumption

end Vive.Core.Check.OperandScope
