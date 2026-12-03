-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Dispatch
import Vive.Std.Primitives

/-! Standard-library instructions use the shared slot namespace.
    Their initial resolver supplies the bounds. The flow checker
    verifies their operand types when it reaches the instruction. -/
namespace Vive.Core.Check.OperandScope
open Result

def Within (size : Nat) : Arg → Prop
  | .lit _ => True
  | .reg i => i < size

def BankIndices (size : Nat) : IR.Bank → Prop
  | .save n a => n < size ∧ Within size a
  | .restore d n => n < size ∧ d < size
  | .copy d offset src start count => d < size ∧ src < size ∧ Within size offset ∧ Within size start ∧ Within size count
  | .views src _ => src < size
  | .cleanup => True

def ProtocolIndices (size : Nat) : Vive.Std.ProtocolOp Nat → Prop
  | .sendWord _ i | .recvWord _ i => i < size
  | .channel _ | .publication _ | .transaction _ => True

def Deferred (g : Typing.Env) : Op → Prop
  | .endLoans ids => ∀ i ∈ ids, i < g.slots.size
  | .bank op => BankIndices g.slots.size op
  | .protocol op => ProtocolIndices g.slots.size op
  | _ => False

def Resolved (g : Typing.Env) (op : Op) := Typing.HasOperands g op ∨ Deferred g op

theorem present (ok : Ensures (Typing.HasOperands g) run) : Ensures (Resolved g) run := by
  unfold Ensures at *
  exact fun op h => .inl (ok op h)

private theorem named : Ensures (fun i => i < names.length) (Frontend.nameIndex kind name names) := by
  unfold Frontend.nameIndex Ensures
  intro i hit
  cases eq : names.findIdx? (· == name) <;> rw [eq] at hit
  · contradiction
  cases Except.ok.inj hit
  obtain ⟨hi,rfl⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp eq
  exact hi

private theorem argument : Ensures (Within names.length) (Frontend.wordArg names token) := by
  unfold Frontend.wordArg
  split
  · split <;> first | exact ensures_throw _ | exact (ensures_pure _).mpr True.intro
  apply through named
  exact fun _ hi => (ensures_pure _).mpr hi

theorem bank : Ensures (BankIndices names.length) (Frontend.bankOperation names words) := by
  opcodeCases Frontend.bankOperation
  case views =>
    apply ensures_bind.mpr
    rintro ⟨body,rest⟩ _
    split <;> try exact ensures_throw _
    simp only [pure_bind]
    apply through named
    exact fun _ hi => (ensures_pure _).mpr hi
  case fallback => exact ensures_throw _
  all_goals repeat' first
    | apply through named; intro _ _
    | apply through argument; intro _ _
    | apply (ensures_pure _).mpr
  all_goals repeat' first | assumption | constructor

private theorem channelPrimitive : Ensures (ProtocolIndices names.length) (Vive.Std.Primitives.channelPrimitive names words) := by
  opcodeCases Vive.Std.Primitives.channelPrimitive
  case fallback => exact ensures_throw _
  all_goals first
    | exact (ensures_pure _).mpr True.intro
    | (apply through named; exact fun _ hi => (ensures_pure _).mpr hi)

private theorem library : Ensures (ProtocolIndices names.length) (Vive.Std.Primitives.libraryPrimitive lib names words) := by
  unfold Vive.Std.Primitives.libraryPrimitive
  split
  all_goals repeat' first
    | exact (ensures_pure _).mpr True.intro
    | exact ensures_throw _
    | simp only [bind_pure,channelPrimitive]
    | split

theorem protocol : Ensures (ProtocolIndices names.length) (Vive.Std.Primitives.lower imports names words) := by
  unfold Vive.Std.Primitives.lower
  repeat' first | exact ensures_throw _ | split
  simp only [ensures_bind,library,implies_true]

end Vive.Core.Check.OperandScope
