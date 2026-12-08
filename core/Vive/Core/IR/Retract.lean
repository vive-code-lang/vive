-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ReadMap

/-! A partial operand translation that agrees with a total mapping
    on its domain gives the same instruction whenever it succeeds. -/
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
  case openWindow w => cases w; rename_i d src start count series; cases series <;> rfl
  all_goals simp [Id.run, mapOperands, traverse, List.mapM_id, mapped, Function.comp_def]

theorem map_id (op : Operation S A) : op.mapOperands (fun _ x => x) id = op := by
  cases op <;> try rfl
  case' destination op | object op | host op | protocol op | bank op => cases op <;> try rfl
  case scalar d expr => cases expr <;> rfl
  case openWindow w => cases w; rename_i d src start count series; cases series <;> rfl
  all_goals simp [Id.run, mapOperands, traverse, List.mapM_id]

private def Matches (x : Option α) (y : Id α) := ∀ a, x = some a → a = y

private theorem pureMatches (x : α) : Matches (pure x) (pure x) := fun _ h => Option.some.inj h.symm

private theorem bindMatches {o : Option α} {x : Id α} {f : α → Option β} {g : α → Id β}
    (first : Matches o x) (next : ∀ v, Matches (f v) (g v)) : Matches (o >>= f) (x >>= g) := by
  intro b done
  cases o with
  | none => contradiction
  | some a =>
    cases first a rfl
    exact next _ _ done

private theorem listMatches {s : α → Option β} {t : α → Id β} (h : ∀ v, Matches (s v) (t v)) (xs : List α) :
    Matches (xs.mapM s) (xs.mapM t) := by
  induction xs with
  | nil => exact pureMatches _
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact bindMatches (h x) (fun _ => bindMatches ih (fun _ => pureMatches _))

private theorem optionMatches {s : α → Option β} {t : α → Id β} (h : ∀ v, Matches (s v) (t v)) (x : Option α) :
    Matches (x.mapM s) (x.mapM t) := by
  cases x with
  | none => exact pureMatches _
  | some a => exact bindMatches (h a) (fun _ => pureMatches _)

private theorem scalarMatches {s : S → Option T} {s' : S → Id T} {w : A → Option B} {w' : A → Id B} (op : ScalarOp S A)
    (slot : ∀ i, Matches (s i) (s' i)) (word : ∀ a, Matches (w a) (w' a)) :
    Matches (op.traverse s w) (op.traverse s' w') := by
  cases op <;> simp only [ScalarOp.traverse]
  all_goals repeat' first | exact slot _ | exact word _ | exact pureMatches _ | apply bindMatches | intro

private theorem operandsMatch {s : IR.Role → S → Option T} {s' : IR.Role → S → Id T}
    {w : A → Option B} {w' : A → Id B} (op : Operation S A)
    (slot : ∀ r i, Matches (s r i) (s' r i)) (word : ∀ a, Matches (w a) (w' a)) :
    Matches (op.traverse s w) (op.traverse s' w') := by
  cases op
  case' destination op | object op | host op | protocol op | bank op => cases op
  case' openWindow win => cases win
  all_goals simp only [traverse]
  all_goals repeat' first
    | exact slot _ _
    | exact word _
    | exact pureMatches _
    | apply bindMatches
    | apply listMatches
    | apply optionMatches
    | exact scalarMatches _ (slot _) word
    | intro

theorem traverse_eq_map (op : Operation S A) {s : IR.Role → S → Option T} {s' : IR.Role → S → T}
    {w : A → Option B} {w' : A → B}
    (slot : ∀ r i x, s r i = some x → x = s' r i) (word : ∀ a x, w a = some x → x = w' a)
    (done : op.traverse s w = some out) : out = op.mapOperands s' w' :=
  operandsMatch op slot word out done

end Vive.Core.Operation
