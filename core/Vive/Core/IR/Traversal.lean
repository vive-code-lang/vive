-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Retract

/-! Relate two interpretations of the same operand traversal. This
    lets clients interpret a production fold through its list of roles. -/

namespace Vive.Core.Operation

private def Related (r : σ → τ → Prop) (x : StateM σ α) (y : StateM τ β) : Prop :=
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
  cases op <;> simp only [ScalarOp.traverse]
  all_goals repeat' first | exact slot _ | exact word _ | exact pureRelated _ _ | apply bindRelated | intro

private theorem related {s : IR.Role → S → StateM σ T} {s' : IR.Role → S → StateM τ U}
    {w : A → StateM σ B} {w' : A → StateM τ C} (op : Operation S A)
    (slot : ∀ role i, Related r (s role i) (s' role i)) (word : ∀ a, Related r (w a) (w' a)) :
    Related r (op.traverse s w) (op.traverse s' w') := by
  cases op
  case' destination op | object op | host op | protocol op | bank op => cases op
  case' openWindow win => cases win
  all_goals simp only [Operation.traverse]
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
  let one := fun (f : σ → IR.Role → S → σ) role i => (fun x => (i,f x role i) : StateM σ S)
  let two := fun (f : τ → IR.Role → S → τ) role i => (fun x => (i,f x role i) : StateM τ S)
  let aw := fun k => (fun x => (k,w x k) : StateM σ A)
  let bw := fun k => (fun y => (k,w' y k) : StateM τ A)
  have hs : ∀ role i, Related rel (one s role i) (two s' role i) :=
    fun role i x y h => slot role i x y h
  have hw : ∀ k, Related rel (aw k) (bw k) := fun k x y h => word k x y h
  exact related op hs hw a b init

theorem foldOperands_map (op : Operation S A) (s : IR.Role → S → T) (w : A → B) (init : σ)
    (slot : σ → IR.Role → T → σ) (word : σ → B → σ) :
    (op.mapOperands s w).foldOperands init slot word =
      op.foldOperands init (fun st role i => slot st role (s role i)) (fun st x => word st (w x)) := by
  dsimp only [foldOperands]
  rw [traverse_map]
  let one := fun role i => (fun st => (s role i,slot st role (s role i)) : StateM σ T)
  let two := fun role i => (fun st => (i,slot st role (s role i)) : StateM σ S)
  let left := fun i => (fun st => (w i,word st (w i)) : StateM σ B)
  let right := fun i => (fun st => (i,word st (w i)) : StateM σ A)
  have hs : ∀ role i, Related Eq (one role i) (two role i) :=
    fun role i _ _ h => congrArg (fun x => slot x role (s role i)) h
  have hw : ∀ i, Related Eq (left i) (right i) :=
    fun i _ _ h => congrArg (fun x => word x (w i)) h
  exact related op hs hw init init rfl

end Vive.Core.Operation
