-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Choose
import ViveProofs.Libraries.BTree.Append.Fetch
import ViveProofs.Libraries.BTree.Append.History

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort
open Relations (Trees)

/-- The row held between iterations belongs to the original rank
    just consumed by that side. The output prefix excludes it. -/
structure Round (p : Checked) (pol : RunPolicy) (q : CheckedProc) (P : Post) (t : Trees) (res : Arena)
    (i j : Nat) (dst : Dense) (m : Memory) : Prop where
  start : ∀ a : Side t.a i, ∀ b : Side t.b j, Runs p pol q m P 29 (bank res dst a b none none)
  heldA : i < t.a.n → ∀ a : Side t.a (i+1), ∀ b : Side t.b j, Runs p pol q m P 44 (bank res dst a b (some (t.a.pair i)) none)
  heldB : j < t.b.n → ∀ a : Side t.a i, ∀ b : Side t.b (j+1), Runs p pol q m P 52 (bank res dst a b none (some (t.b.pair j)))
  endA : i = t.a.n → ∀ a : Side t.a i, ∀ b : Side t.b j, Runs p pol q m P 63 (bank res dst a b none none)
  endB : j = t.b.n → ∀ a : Side t.a i, ∀ b : Side t.b j, Runs p pol q m P 69 (bank res dst a b none none)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {t : Trees} {P : Post} {dst : Dense}

/-- Emitting one item always advances at least one logical cut. -/
theorem round (g : Layout p q t.a.projection) (ok : Progress t i j dst)
    (done : i=t.a.n → j=t.b.n → ∀ a : Side t.a i, ∀ b : Side t.b j, Runs p pol q m P 75 (bank res dst a b none none))
    (more : ∀ {l r k v old}, (e : Emit t i j l r k v old) →
      Round p pol q P t res l r (dst.push k v (ok.can e)) (disposed old m)) :
    Round p pol q P t res i j dst m := by
  have flushA (live : i < t.a.n) (end_ : j=t.b.n) (a : Side t.a (i+1)) (b : Side t.b j) :
      Runs p pol q m P 73 (bank res dst a b (some (t.a.pair i)) none) := by
    have e : Emit t i j (i+1) j _ _ none := .left live (fun h => by omega)
    exact store g false (g.body.site 73) dst (ok.can e) _ a b (jump (g.body.site 74) ((more e).endB end_ a b))
  have flushB (end_ : i=t.a.n) (live : j < t.b.n) (a : Side t.a i) (b : Side t.b (j+1)) :
      Runs p pol q m P 67 (bank res dst a b none (some (t.b.pair j))) := by
    have e : Emit t i j i (j+1) _ _ none := .right live (fun h => by omega)
    exact store g true (g.body.site 67) dst (ok.can e) _ a b (jump (g.body.site 68) ((more e).endA end_ a b))
  have drainB (end_ : i=t.a.n) (a : Side t.a i) (b : Side t.b j) :
      Runs p pol q m P 63 (bank res dst a b none none) :=
    Fetch.fromRight g .drainRight rfl a b (fun live b => flushB end_ live a b) (fun empty => done end_ empty a b)
  have drainA (end_ : j=t.b.n) (a : Side t.a i) (b : Side t.b j) :
      Runs p pol q m P 69 (bank res dst a b none none) :=
    Fetch.fromLeft g .drainLeft rfl a b (fun live a => flushA live end_ a b) (fun empty => done empty end_ a b)
  have pair (l : i < t.a.n) (r : j < t.b.n) (a : Side t.a (i+1)) (b : Side t.b (j+1)) :
      Runs p pol q m P 38 (both res dst a b) := by
    refine choose g a b l r ?_ ?_ ?_
    · intro less
      have e : Emit t i j (i+1) j _ _ none := .left l (fun _ => less)
      exact store g false (g.body.site 51) dst (ok.can e) _ a b ((more e).heldB r a b)
    · intro greater
      have e : Emit t i j i (j+1) _ _ none := .right r (fun _ => greater)
      exact store g true (g.body.site 43) dst (ok.can e) _ a b ((more e).heldA l a b)
    · intro tie
      have e := Emit.tied l r tie
      exact store g true (g.body.site 59) dst (ok.can e) _ a b
        (jump (g.body.site 60) (jump (g.body.site 61) ((more e).start a b)))
  refine ⟨?_,?_,?_,drainB,drainA⟩
  · intro a b
    refine Fetch.fromLeft g .first rfl a b ?_ (fun end_ => drainB end_ a b)
    intro l a
    exact Fetch.fromRight g .second rfl a b (fun r b => pair l r a b) (fun end_ => flushA l end_ a b)
  · intro l a b
    exact Fetch.fromRight g .nextRight rfl a b (fun r b => pair l r a b) (fun end_ => flushA l end_ a b)
  · intro r a b
    exact Fetch.fromLeft g .nextLeft rfl a b (fun l a => pair l r a b) (fun end_ => flushB end_ r a b)

theorem merge (g : Layout p q t.a.projection)
    (done : ∀ out mem, History t dst start t.a.n t.b.n out mem →
      ∀ a : Side t.a t.a.n, ∀ b : Side t.b t.b.n, Runs p pol q mem P 75 (bank res out a b none none))
    (run : History t dst start i j out m) : Round p pol q P t res i j out m := by
  have reach (fuel : Nat) : ∀ i j out m, t.a.n+t.b.n ≤ i+j+fuel → History t dst start i j out m →
      Round p pol q P t res i j out m := by
    induction fuel with
    | zero =>
      intro i j out m bound h
      refine round g h.progress (by rintro rfl rfl;exact done _ _ h) ?_
      intro _ _ _ _ _ e
      have := e.grow h.progress.left h.progress.right
      omega
    | succ fuel ih =>
      intro i j out m bound h
      refine round g h.progress (by rintro rfl rfl;exact done _ _ h) ?_
      intro _ _ _ _ _ e
      have := e.grow h.progress.left h.progress.right
      exact ih _ _ _ _ (by omega) (.step h e (h.progress.can e))
  exact reach (t.a.n+t.b.n) i j out m (by omega) run

end ViveProofs.Libraries.BTree.Append
