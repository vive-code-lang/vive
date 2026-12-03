-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands

/-! Relate two interpretations of the same operand traversal. This
    lets clients interpret a production fold through its list of roles. -/

namespace Vive.Core.Operation

private def Related (r : σ → τ → Prop) (x : StateM σ α) (y : StateM τ α) : Prop :=
  ∀ a b, r a b → (x.run a).1 = (y.run b).1 ∧ r (x.run a).2 (y.run b).2

private theorem pureRelated {r : σ → τ → Prop} (x : α) : Related r (pure x) (pure x) :=
  fun _ _ h => ⟨rfl,h⟩

private theorem bindRelated {r : σ → τ → Prop} {x : StateM σ α} {y : StateM τ α}
    {f : α → StateM σ β} {g : α → StateM τ β}
    (eq : Related r x y) (after : ∀ v, Related r (f v) (g v)) :
    Related r (x >>= f) (y >>= g) := by
  intro a b h
  obtain ⟨same,next⟩ := eq a b h
  have end_ := after (x.run a).1 _ _ next
  change (((f (x.run a).1).run _).1 = ((g (y.run b).1).run _).1) ∧
    r ((f (x.run a).1).run _).2 ((g (y.run b).1).run _).2
  rw [← same]
  exact end_

private theorem listRelated {r : σ → τ → Prop} {f : α → StateM σ β} {g : α → StateM τ β}
    (h : ∀ a, Related r (f a) (g a)) (xs : List α) : Related r (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact pureRelated _
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact bindRelated (h x) (fun _ => bindRelated ih (fun _ => pureRelated _))

private theorem optionRelated {r : σ → τ → Prop} {f : α → StateM σ β} {g : α → StateM τ β}
    (h : ∀ a, Related r (f a) (g a)) (x : Option α) : Related r (x.mapM f) (x.mapM g) := by
  cases x with
  | none => exact pureRelated _
  | some => exact bindRelated (h _) (fun _ => pureRelated _)

variable {σ τ S A T B : Type} {r : σ → τ → Prop}

private theorem scalarRelated {s : S → StateM σ T} {s' : S → StateM τ T}
    {w : A → StateM σ B} {w' : A → StateM τ B} (op : ScalarOp S A)
    (slot : ∀ i, Related r (s i) (s' i)) (word : ∀ a, Related r (w a) (w' a)) :
    Related r (op.traverse s w) (op.traverse s' w') := by
  cases op <;> simp only [ScalarOp.traverse]
  all_goals repeat' first | exact slot _ | exact word _ | exact pureRelated _ | apply bindRelated | intro

private theorem related {s : IR.Role → S → StateM σ T} {s' : IR.Role → S → StateM τ T}
    {w : A → StateM σ B} {w' : A → StateM τ B} (op : Operation S A)
    (slot : ∀ role i, Related r (s role i) (s' role i)) (word : ∀ a, Related r (w a) (w' a)) :
    Related r (op.traverse s w) (op.traverse s' w') := by
  cases op
  case' destination op | object op | host op | protocol op | bank op => cases op
  case' openWindow win => cases win
  all_goals simp only [Operation.traverse]
  all_goals repeat' first
    | exact slot _ _
    | exact word _
    | exact pureRelated _
    | apply bindRelated
    | apply listRelated
    | apply optionRelated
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
    fun role i x y h => ⟨rfl,slot role i x y h⟩
  have hw : ∀ k, Related rel (aw k) (bw k) := fun k x y h => ⟨rfl,word k x y h⟩
  exact (related op hs hw a b init).2

end Vive.Core.Operation
