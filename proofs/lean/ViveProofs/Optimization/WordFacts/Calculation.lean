-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Origin

namespace ViveProofs.Optimization.WordFacts
open Vive.Core SSA SSA.WordFacts

def Ensures (inv : σ → Prop) (post : α → Prop) (run : StateM σ α) :=
  ∀ s, inv s → inv (run s).2 ∧ post (run s).1

namespace Ensures
theorem pure_ {q : α → Prop} (h : q a) : Ensures p q (pure a) := fun _ ok => ⟨ok,h⟩

theorem then_ (h : Ensures p q run_) (k : ∀ x, q x → Ensures p t (f x)) : Ensures p t (run_ >>= f) := by
  intro s ok
  obtain ⟨st,hq⟩ := h s ok
  exact k _ hq _ st

theorem lift (h : Ensures p q run) (conv : ∀ x, q x → t x) : Ensures p t run :=
  fun s ok => ⟨(h s ok).1,conv _ (h s ok).2⟩
end Ensures

def Produces (c : Context) (post : Known → Prop) : Memo.Task c → Prop
  | .done k => post k
  | .read v _ then_ => ∀ k, Covers (Origin c v) k → Produces c post (then_ k)

theorem Produces.lift (h : Produces c q job) (map : ∀ k, q k → t k) : Produces c t job := by
  induction job with
  | done k => exact map k h
  | read _ _ _ ih => exact fun k ok => ih k (h k ok)

def Supplies (c : Context) (post : α → Prop) (action : Memo.Build c α) :=
  ∀ (goal : Known → Prop) (next : α → Memo.Task c),
    (∀ x, post x → Produces c goal (next x)) → Produces c goal (action next)

namespace Supplies
theorem pure_ {q : α → Prop} (h : q a) : Supplies c q (pure a) :=
  fun _ _ next => next _ h

theorem then_ (h : Supplies c q action) (k : ∀ x, q x → Supplies c t (f x)) :
    Supplies c t (action >>= f) :=
  fun goal next end_ => h goal _ fun x hx => k x hx goal next end_

theorem lift (h : Supplies c q action) (map : ∀ x, q x → t x) : Supplies c t action :=
  fun goal next end_ => h goal next fun x hx => end_ x (map x hx)
end Supplies

variable {c : Context} {value : Words}

private theorem choose (a : Covers (value l) s) (b : Covers (value r) t)
    (left : Supplies c (Covers (value u)) x) (right : Supplies c (Covers (value v)) y) :
    Supplies c (Covers (Calculates value i (.select cmp slot l r u v))) (match compare? cmp s t with
      | some take => if take then x else y
      | none => do return selectArms cmp l r u v s t (← x) (← y)) := by
  split
  · rename_i take hit
    cases take <;> simp only [Bool.false_eq_true,↓reduceIte]
    · refine right.lift ?_
      rintro fact used z ⟨w,h,left,right,got⟩
      exact used z (by simpa [comparison (a w left) (b h right) hit] using got.1)
    · refine left.lift ?_
      rintro fact used z ⟨w,h,left,right,got⟩
      exact used z (by simpa [comparison (a w left) (b h right) hit] using got.1)
  · apply left.then_
    intro u uh
    apply right.then_
    intro v vh
    apply Supplies.pure_
    rintro z ⟨w,h,l_,r_,got⟩
    have rel := cmp.edge_sound w h
    cases side : cmp.eval w h <;> rw [side] at rel <;> simp only [side,Bool.false_eq_true,↓reduceIte] at got
    · exact joined_right (onArm_matches (a _ l_) (b _ r_) (vh _ got.1) rel got.2.1 got.2.2)
    · exact joined_left (onArm_matches (a _ l_) (b _ r_) (uh _ got.1) rel got.2.1 got.2.2)

theorem operation_sound {op : WordOp} {read : (w : Word) → w ∈ Memo.operands op → Memo.Build c Known}
    (h : ∀ w mem, Supplies c (Covers (value w)) (read w mem)) :
    Supplies c (Covers (Calculates value dst op)) (Memo.operation op dst read) := by
  unfold Memo.operation
  split
  · exact h _ _
  · apply (h _ _).then_
    intro f af
    apply Supplies.pure_
    rintro _ ⟨x,src,rfl⟩
    exact counted _ (af x src)
  · exact Supplies.pure_ narrow
  · apply Supplies.pure_
    split
    · exact fun _ h => within UInt64.zero_le (h ‹_›)
    · exact anything
  · apply (h _ _).then_
    intro f af
    apply (h _ _).then_
    intro g bg
    apply Supplies.pure_
    rintro _ ⟨x,y,ax,by_,pos,rfl⟩
    exact divmod (af x ax) (bg y by_) pos _
  · apply (h _ _).then_
    intro f af
    apply (h _ _).then_
    intro g bg
    apply Supplies.pure_
    rintro _ ⟨x,y,ax,by_,rfl⟩
    exact binary (af x ax) (bg y by_) _
  · apply (h _ _).then_
    intro f af
    apply (h _ _).then_
    intro g bg
    exact choose af bg (h _ _) (h _ _)
  · exact Supplies.pure_ narrow
  · exact Supplies.pure_ narrow
  · exact Supplies.pure_ anything

end ViveProofs.Optimization.WordFacts
