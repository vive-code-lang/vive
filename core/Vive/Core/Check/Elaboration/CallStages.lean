-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.Calls
import Vive.Core.Result.Lists

/-! Frame properties shared by the admission and source correspondence proofs. -/
namespace Vive.Core.Check.Elaboration
open Result

/-- Reconstruct the procedure whose type parameters, owner and slots
    the argument checker reads. Only the correspondence proofs need it. -/
def Builder.frame (b : Builder) (visible : Proc) : Proc :=
  if b.slots.size == b.originalArity then visible else
    let slots := b.slots.toList
    let arity := visible.args.length
    {visible with args := slots.take arity, locals := slots.drop arity}

theorem Builder.frame_header (b : Builder) (d : Proc) :
    (b.frame d).origin = d.origin ∧ (b.frame d).params = d.params := by
  unfold Builder.frame
  split <;> exact ⟨rfl,rfl⟩

theorem Frames.read_eq (f : Frames visible d) (b : Builder) :
    f.read b = Caller.ofProc (b.frame visible) := by
  unfold Frames.read
  split
  · rename_i same
    rw [Builder.frame,if_pos same,f.caller_eq]
  · rename_i more
    rw [←Caller.indexed_eq]
    simp [Caller.indexed,Builder.frame,more,Proc.slots]

theorem Frames.actual_eq (f : Frames visible d) (b : Builder) :
    f.actual b = (OperandScope.ofProc (b.frame visible)).callActual := by
  unfold Frames.actual
  split
  · rename_i same
    rw [f.scope_eq,Builder.frame,if_pos same]
  · rename_i more
    have slots : b.slots = (b.frame visible).slots.toArray := by simp [Builder.frame,more,Proc.slots]
    rw [←OperandScope.fromNames_eq b.positions slots]
    rfl

/-- Project a quoted operand in the actual checker to the ordered
    descriptor model used by the source and native byte proofs. -/
theorem Builder.byte_binding (b : Builder) (d : Proc) (line : Line) (token : String)
    (quoted : ByteLiterals.quoted token) :
    (b.literal d line token).map (fun (next, name) => (name, next.byteLiterals.data)) =
      (ByteLiterals.decode token).map (fun bytes => ByteLiterals.bind b.byteLiterals.data bytes line.location) := by
  simp only [Builder.literal, quoted, if_true]
  cases ByteLiterals.decode token with
  | error => rfl
  | ok bytes =>
    simp only [bind,Except.bind,pure,Except.pure,Except.map]
    have same := b.byteLiterals.bind_eq bytes line.location
    generalize b.byteLiterals.bind bytes line.location = pair at same ⊢
    obtain ⟨name, next⟩ := pair
    by_cases reuse : (next.data.size == b.byteLiterals.data.size) = true <;>
      simp only [reuse,↓reduceIte] <;> exact congrArg Except.ok same

/-- Literal and argument storage can grow the frame without changing
    earlier instructions, their bindings or the product-opening plan. -/
structure Retained (b c : Builder) : Prop where
  arity : c.originalArity = b.originalArity
  plan : c.plan = b.plan
  lines : c.lines = b.lines
  calls : c.calls = b.calls

theorem literal_keeps {b : Builder} (ok : b.literal d site token = .ok pair) : Retained b pair.1 := by
  simp only [Builder.literal,pure_bind] at ok
  split at ok <;> obtain ⟨v,_,ok⟩ := bind_ok ok
  · generalize b.byteLiterals.bind v site.location = bound at ok
    obtain ⟨_,_⟩ := bound
    split at ok <;> cases Except.ok.inj ok <;> exact ⟨rfl,rfl,rfl,rfl⟩
  cases v
  · cases Except.ok.inj ok; exact ⟨rfl,rfl,rfl,rfl⟩
  dsimp only at ok
  split at ok <;> cases Except.ok.inj ok <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem bindNames_keeps {frames : Frames visible d} (hit : bindNames rs frames callee site b tokens = .ok (last,names))
    (inv : Builder → Prop) (initial : inv b)
    (step : ∀ {before lit : Builder} {token root formal copy placed name},
      inv before → before.literal d site token = .ok (lit,root) →
      PlaceOperands.actual rs d site lit.toBuilder root (some formal) copy = .ok (placed,name) →
      inv {lit with toBuilder := placed}) : inv last := by
  simp only [bindNames,DeclaredSlots.eq_direct frames.declared,Vive.Analysis.Indexed.foldPairsM_unindexed] at hit
  apply forIn_inv hit (fun st => inv st.1) initial
  rintro ⟨token,formal⟩ _ st _ prior ok
  dsimp only at ok
  split at ok <;> simp only [bind_assoc,pure_bind] at ok
  · cases Except.ok.inj ok; exact prior
  · obtain ⟨⟨lit,value⟩,used,ok⟩ := bind_ok ok
    obtain ⟨⟨places,n⟩,place,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    exact step prior used place

/-- The successful decisions for the ordered operands all use the same
    storage operation. Frame invariants only need its typed cases. -/
theorem materialize_keeps (ok : materializeArgs rs callee name ts site pc edge reentry b operands = .ok filled)
    (inv : CallArgs → Prop) (start : inv {builder := b})
    (issue : ∀ (args : CallArgs) pos (op : Operand) (how : op.Storage),
      inv args → inv (args.issue site pc edge reentry pos op how)) : inv filled := by
  simp only [materializeArgs,Vive.Analysis.Indexed.foldPairsM,bind_assoc,pure_bind] at ok
  apply forIn_inv ok inv start
  rintro ⟨⟨op,formal⟩,pos⟩ _ st _ prior run
  obtain ⟨how,_,done⟩ := bind_ok run
  cases Except.ok.inj done
  exact issue _ _ op how prior

theorem rebindResults_keeps {args : CallArgs}
    (hit : args.rebindResults tokens matches_ = .ok last)
    (inv : Builder → Prop) (initial : inv args.builder)
    (step : ∀ b i origins, inv b → inv (b.modify i (fun s => {s with origins}) (fun _ => rfl))) :
    inv last := by
  simp only [CallArgs.rebindResults,bind_pure] at hit
  split at hit
  · cases Except.ok.inj hit; exact initial
  apply forIn_inv hit inv initial
  intro n _ b _ prior ok
  split at ok
  · obtain ⟨i,_,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    exact step _ _ _ prior
  · cases Except.ok.inj ok; exact prior

end Vive.Core.Check.Elaboration
