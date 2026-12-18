-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands

/-! Reduce the traversal on each constructor with dsimp. This lets
    executable clients use the fold law without linking the matcher
    used by proofs that split an arbitrary operation. -/

namespace Vive.Core.Operation

theorem runBind (a : StateM σ α) (f : α → StateM σ β) (b : σ) :
    (a >>= f).run b = (f (a.run b).1).run (a.run b).2 := rfl

theorem runMap (a : StateM σ α) (f : α → β) (b : σ) :
    (f <$> a).run b = (f (a.run b).1,(a.run b).2) := rfl

theorem runPure (a : α) (b : σ) : (pure a : StateM σ α).run b = (a,b) := rfl

theorem pureList (xs : List α) : (xs.mapM pure : StateM σ (List α)) = pure xs := by
  simpa using List.mapM_pure (m := StateM σ) (l := xs) (f := id)

/-- The final states obey the relation whenever the entry states do. -/
def Related (r : σ → τ → Prop) (x : StateM σ α) (y : StateM τ β) : Prop :=
  ∀ a b, r a b → r (x.run a).2 (y.run b).2

private theorem pureRelated {r : σ → τ → Prop} (x : α) (y : β) : Related r (pure x) (pure y) :=
  fun _ _ h => h

private theorem bindRelated {r : σ → τ → Prop} {x : StateM σ α} {y : StateM τ β}
    {f : α → StateM σ γ} {g : β → StateM τ δ}
    (eq : Related r x y) (after : ∀ v w, Related r (f v) (g w)) :
    Related r (x >>= f) (y >>= g) :=
  fun a b h => after (x.run a).1 (y.run b).1 _ _ (eq a b h)

private theorem listRelated {r : σ → τ → Prop} {f : α → StateM σ β} {g : α → StateM τ γ}
    (h : ∀ a, Related r (f a) (g a)) (xs : List α) : Related r (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact pureRelated _ _
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact bindRelated (h x) (fun _ _ => bindRelated ih (fun _ _ => pureRelated _ _))

private theorem optionRelated {r : σ → τ → Prop} {f : α → StateM σ β} {g : α → StateM τ γ}
    (h : ∀ a, Related r (f a) (g a)) (x : Option α) : Related r (x.mapM f) (x.mapM g) := by
  cases x with
  | none => exact pureRelated _ _
  | some => exact bindRelated (h _) (fun _ _ => pureRelated _ _)

variable {σ τ S A T B U C : Type} {r : σ → τ → Prop}

private theorem openRelated {s : S → StateM σ T} {s' : S → StateM τ U}
    (a : OpenArg S) (slot : ∀ i, Related r (s i) (s' i)) :
    Related r (a.traverse s) (a.traverse s') := by
  cases a <;> first | exact pureRelated _ _ | exact bindRelated (slot _) (fun _ _ => pureRelated _ _)

private theorem scalarRelated {s : S → StateM σ T} {s' : S → StateM τ U}
    {w : A → StateM σ B} {w' : A → StateM τ C} (op : ScalarOp S A)
    (slot : ∀ i, Related r (s i) (s' i)) (word : ∀ a, Related r (w a) (w' a)) :
    Related r (op.traverse s w) (op.traverse s' w') := by
  cases op <;> dsimp only [ScalarOp.traverse]
  all_goals repeat' first | exact slot _ | exact word _ | exact pureRelated _ _ | apply bindRelated | intro

theorem traverse_rel {s : IR.Role → S → StateM σ T} {s' : IR.Role → S → StateM τ U}
    {w : A → StateM σ B} {w' : A → StateM τ C} (op : Operation S A)
    (slot : ∀ role i, Related r (s role i) (s' role i)) (word : ∀ a, Related r (w a) (w' a)) :
    Related r (op.traverse s w) (op.traverse s' w') := by
  cases op
  case' destination op | object op | host op | protocol op | bank op => cases op
  case' openWindow win => cases win
  all_goals dsimp only [Operation.traverse]
  all_goals repeat' first
    | exact slot _ _
    | exact word _
    | exact pureRelated _ _
    | apply bindRelated
    | apply listRelated
    | apply optionRelated
    | exact openRelated _ (slot _)
    | exact scalarRelated _ (slot _) word
    | intro

theorem foldOperands_rel (op : Operation S A) (rel : σ → τ → Prop)
    (s : σ → IR.Role → S → σ) (s' : τ → IR.Role → S → τ)
    (w : σ → A → σ) (w' : τ → A → τ)
    (init : rel a b) (slot : ∀ role i x y, rel x y → rel (s x role i) (s' y role i))
    (word : ∀ k x y, rel x y → rel (w x k) (w' y k)) :
    rel (op.foldOperands a s w) (op.foldOperands b s' w') := by
  unfold foldOperands
  apply traverse_rel op _ _ a b init
  · exact slot
  · exact word

end Vive.Core.Operation
