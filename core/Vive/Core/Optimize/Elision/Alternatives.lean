-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Certificate

namespace Vive.Core.Optimizer.Elision

@[specialize] private def foldUntil (done : α → Bool) (visit : α → β → α) : List β → α → α
  | [], state => state
  | x :: xs, state => if done state then state else foldUntil done visit xs (visit state x)

/-- Visit reductions in certificate order. Each failure can update the
    search state. Only try forwarding the goal when no reduction worked. -/
def Edge.tryAlternatives (e : Edge) (g : Form) (hints : List Nat)
    (initial : α) (done : α → Bool) (visit : α → Row → α) : α :=
  foldUntil done visit (e.alternatives g hints) initial

@[inline] private def tryDirect (e : Edge) (g : Form) (hints : List Nat)
    (initial : α) (done : α → Bool) (visit : α → Row → α) : α :=
  match e.writes with
  | none => initial
  | some slots =>
    let reduced := foldUntil done (fun state (r : Rule) =>
      foldUntil done (fun s k =>
        (r.reduce g slots k).elim s (visit s)) (r.factors g hints) state) e.rules initial
    if done reduced then reduced else
      if g.Untouched slots then visit reduced [g] else reduced

private theorem foldUntil_done {done : α → Bool} {visit : α → β → α}
    {xs : List β} {s : α} (h : done s) : foldUntil done visit xs s = s := by
  cases xs <;> simp [foldUntil,h]

private theorem foldUntil_append (done : α → Bool) (visit : α → β → α)
    (xs ys : List β) (s : α) :
    foldUntil done visit (xs ++ ys) s = foldUntil done visit ys (foldUntil done visit xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih =>
    by_cases h : done s
    · simp only [foldUntil_done h]
    · simp [foldUntil,h,ih]

private theorem foldUntil_filterMap (done : α → Bool) (visit : α → β → α)
    (f : γ → Option β) (xs : List γ) (s : α) :
    foldUntil done visit (xs.filterMap f) s =
    foldUntil done (fun s x => (f x).elim s (visit s)) xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x _ ih =>
    by_cases h : done s
    · simp only [foldUntil_done h]
    · cases e : f x <;> simp [List.filterMap_cons,foldUntil,h,e,ih]

private theorem foldUntil_flatMap (done : α → Bool) (visit : α → β → α)
    (f : γ → List β) (xs : List γ) (s : α) :
    foldUntil done visit (xs.flatMap f) s =
    foldUntil done (fun s x => foldUntil done visit (f x) s) xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih =>
    by_cases h : done s
    · simp only [foldUntil_done h]
    · simp [foldUntil_append,foldUntil,h,ih]

/-- Stop after the first success without constructing the remaining alternatives. -/
@[csimp] private theorem tryAlternatives_eq : @Edge.tryAlternatives = @tryDirect := by
  funext α e g hints initial done visit
  unfold Edge.tryAlternatives Edge.alternatives tryDirect
  cases e.writes with
  | none => rfl
  | some slots =>
    by_cases keep : g.Untouched slots <;>
      simp only [keep,ite_true,ite_false,foldUntil_append,foldUntil,
        foldUntil_flatMap,foldUntil_filterMap,ite_self]

/-- Return the first successful result when failed reductions carry no state. -/
@[inline] def Edge.findSome? (e : Edge) (g : Form) (check : Row → Option α) : Option α :=
  e.tryAlternatives g [] none Option.isSome fun _ => check

theorem Edge.findSome?_eq (e : Edge) (g : Form) (check : Row → Option α) :
    e.findSome? g check = (e.alternatives g []).findSome? check := by
  unfold Edge.findSome? Edge.tryAlternatives
  generalize e.alternatives g [] = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : check x with
    | none => simpa [foldUntil,h] using ih
    | some a => simp [foldUntil,h,foldUntil_done]

end Vive.Core.Optimizer.Elision
