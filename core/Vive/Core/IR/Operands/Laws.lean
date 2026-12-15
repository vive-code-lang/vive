-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands

/-! A pure operand map composes with any lawful traversal. Generate the
    shared match equations here so executable clients of the traversal
    need no matcher for splitting the instruction into proof cases. -/

namespace Vive.Core.Operation

variable {S A T B : Type}

private theorem mapped {m : Type → Type} [Monad m] [LawfulMonad m] (xs : List S) (s : S → T) (t : T → m U) :
    (xs.map s).mapM t = xs.mapM (t ∘ s) := by
  induction xs <;> simp [*,List.mapM_cons]

theorem traverse_map {m : Type → Type} [Monad m] [LawfulMonad m] (op : Operation S A)
    (s : IR.Role → S → T) (w : A → B) (t : IR.Role → T → m U) (v : B → m C) :
    (op.mapOperands s w).traverse t v = op.traverse (fun r i => t r (s r i)) (v ∘ w) := by
  cases op <;> try rfl
  case' destination op | object op | host op | protocol op | bank op => cases op <;> try rfl
  case scalar d expr => cases expr <;> rfl
  case fillRange _ first _ _ => cases first <;> rfl
  case openWindow w => cases w; rename_i d src start count series; cases series <;> rfl
  case openScalar d fn args =>
    have h : OpenArg.traverse (t .read) ∘ OpenArg.traverse (m := Id) (s .read) =
        OpenArg.traverse (fun i => t .read (s .read i)) := by funext a; cases a <;> rfl
    simp [Id.run, mapOperands, traverse, List.mapM_id, mapped, h]
  all_goals simp [Id.run, mapOperands, traverse, List.mapM_id, mapped, Function.comp_def]

theorem mapOperands_comp (op : Operation S A)
    (slot : IR.Role → S → T) (word : A → B) (next : IR.Role → T → U) (arg : B → C) :
    (op.mapOperands slot word).mapOperands next arg =
      op.mapOperands (fun role i => next role (slot role i)) (arg ∘ word) :=
  traverse_map (m := Id) op slot word next arg

theorem mapOperands_identity (op : Operation S A) : op.mapOperands (fun _ => id) id = op := by
  cases op <;> try rfl
  case' destination op | object op | host op | protocol op | bank op => cases op <;> try rfl
  case scalar d expr => cases expr <;> rfl
  case fillRange _ first _ _ => cases first <;> rfl
  case openWindow w => cases w; rename_i d src start count series; cases series <;> rfl
  case openScalar d fn args =>
    have h : OpenArg.traverse (m := Id) (id : S → S) = id := by funext a; cases a <;> rfl
    simp [Id.run,mapOperands,traverse,List.mapM_id,h]
  all_goals simp [Id.run,Operation.mapOperands,Operation.traverse,List.mapM_id]

attribute [local simp] Operation.traverse ScalarOp.traverse

end Vive.Core.Operation
