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

variable {inv : σ → Prop} {value : Words}

private theorem choose (a : Covers (value l) s) (b : Covers (value r) t)
    (left : Ensures inv (Covers (value u)) x) (right : Ensures inv (Covers (value v)) y) :
    Ensures inv (Covers (Calculates value i (.select cmp slot l r u v))) (match compare? cmp s t with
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
    apply Ensures.pure_
    rintro z ⟨w,h,l_,r_,got⟩
    have rel := cmp.edge_sound w h
    cases side : cmp.eval w h <;> rw [side] at rel <;> simp only [side,Bool.false_eq_true,↓reduceIte] at got
    · exact joined_right (onArm_matches (a _ l_) (b _ r_) (vh _ got.1) rel got.2.1 got.2.2)
    · exact joined_left (onArm_matches (a _ l_) (b _ r_) (uh _ got.1) rel got.2.1 got.2.2)

theorem operation_sound {op : WordOp} {read : (w : Word) → w ∈ Memo.operands op → StateM σ Known}
    (h : ∀ w mem, Ensures inv (Covers (value w)) (read w mem)) :
    Ensures inv (Covers (Calculates value dst op)) (Memo.operation op dst read) := by
  unfold Memo.operation
  split
  · exact h _ _
  · apply (h _ _).then_
    intro f af
    apply Ensures.pure_
    rintro _ ⟨x,src,rfl⟩
    exact counted _ (af x src)
  · exact Ensures.pure_ narrow
  · apply Ensures.pure_
    split
    · exact fun _ h => within UInt64.zero_le (h ‹_›)
    · exact anything
  · apply (h _ _).then_
    intro f af
    apply (h _ _).then_
    intro g bg
    apply Ensures.pure_
    rintro _ ⟨x,y,ax,by_,pos,rfl⟩
    exact divmod (af x ax) (bg y by_) pos _
  · apply (h _ _).then_
    intro f af
    apply (h _ _).then_
    intro g bg
    apply Ensures.pure_
    rintro _ ⟨x,y,ax,by_,rfl⟩
    exact binary (af x ax) (bg y by_) _
  · apply (h _ _).then_
    intro f af
    apply (h _ _).then_
    intro g bg
    exact choose af bg (h _ _) (h _ _)
  · exact Ensures.pure_ narrow
  · exact Ensures.pure_ narrow
  · exact Ensures.pure_ anything

end ViveProofs.Optimization.WordFacts
