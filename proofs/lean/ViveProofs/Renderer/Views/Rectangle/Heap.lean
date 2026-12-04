-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Rectangle.Bounds
import ViveProofs.Renderer.Views.Aliases

/-! Stores preserve the full allocation shape. Reads resolve in
    the original heap under the explicit range-separation test. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle
variable {q : Plan} {j : Job} {initial m : Heap} {x y : Point}

def AtomVal (q : Plan) (j : Job) (initial : Heap) (x : Point) : Atom → UInt64
  | .value a => (a.index x).toUInt64
  | .masked a k => (a.index x).toUInt64 &&& k
  | .sample => ((loc j.src q.input x).load? initial).getD 0 |>.toUInt64

def effect (q : Plan) (j : Job) (initial : Heap) (op : Option Atom) (m : Heap) (x : Point) :=
  match op with
  | none => m
  | some a => (loc j.dst q.output x).put m (AtomVal q j initial x a).toUInt8

structure Holds (q : Plan) (j : Job) (initial m : Heap) : Prop where
  src : Valid q.input j.src j.grid m
  dst : Valid q.output j.dst j.grid m
  memory : ∀ a, q.input=some a → ∀ x, j.grid.bounds x → (loc j.src q.input x).load? m = (loc j.src q.input x).load? initial

theorem Valid.put {pos : Location} (h : Valid v d g m) (k : pos.live m) : Valid v d g (pos.put m val) := by
  intro a eq x b
  obtain ⟨bound,at_,ok⟩ := h _ eq _ b
  exact ⟨bound,at_,(live_after k).mpr ok⟩

theorem Holds.put (h : Holds q j initial m) (gap : C.Views.Rectangle.disjoint j.src j.dst)
    (out : q.output = some a) (b : j.grid.bounds x) : Holds q j initial ((loc j.dst q.output x).put m val) := by
  have ok := (h.dst _ out _ b).2.2
  refine ⟨h.src.put ok,h.dst.put ok,?_⟩
  intro src eq pt live
  rw [resolves ok,if_neg (apart gap h.src h.dst eq out live b),h.memory src eq pt live]

private theorem store (a b : Location) (m : Heap) (x y : UInt8) (hi : a.live m) (hj : b.live m) (neq : a ≠ b) :
    a.put (b.put m y) x = b.put (a.put m x) y := by
  obtain ⟨r,i⟩ := a
  obtain ⟨t,j⟩ := b
  unfold Location.put
  simp only [Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  by_cases same : r=t
  · subst t
    have ne : i≠j := by simpa using neq
    have h : r < m.size := hi.1
    simp only [Array.getElem?_setIfInBounds_self,h,if_true,Option.getD_some,Array.setIfInBounds_setIfInBounds]
    simp only [ByteArray.set!,Array.set!_eq_setIfInBounds]
    rw [Array.setIfInBounds_comm _ _ (Ne.symm ne)]
  · simp only [Array.getElem?_setIfInBounds_ne same,Array.getElem?_setIfInBounds_ne (Ne.symm same)]
    rw [Array.setIfInBounds_comm _ _ (Ne.symm same)]

theorem reordered {op : Option Atom} {xs ys : List Point} (h : Holds q j initial m) (test_ : C.Views.Rectangle.test q j i) (cap : controlled q)
    (ok : op.isSome → q.output.isSome) (perm : xs.Perm ys) (bounds : ∀ p ∈ xs, j.grid.bounds p) :
    xs.foldl (effect q j initial op) m = ys.foldl (effect q j initial op) m := by
  induction perm generalizing m with
  | nil => rfl
  | cons a p ih =>
    simp only [List.foldl_cons]
    apply ih _ (fun k hk => bounds k (.tail _ hk))
    cases op
    · exact h
    · obtain ⟨dst,eq⟩ := Option.isSome_iff_exists.mp (ok rfl)
      exact h.put test_.2.2.2.2.1 eq (bounds a (.head _))
  | swap a b l =>
    by_cases eq : b=a
    · subst b;rfl
    cases op
    · rfl
    · obtain ⟨dst,v⟩ := Option.isSome_iff_exists.mp (ok rfl)
      have x := bounds a (by simp)
      have y := bounds b (by simp)
      have ne : loc j.dst q.output a ≠ loc j.dst q.output b := fun hit => eq (locations cap test_ (ok rfl) x y hit).symm
      simp only [List.foldl_cons,effect]
      rw [store _ _ _ _ _ (h.dst dst v a x).2.2 (h.dst dst v b y).2.2 ne]
  | trans l r ih1 ih2 => exact (ih1 h bounds).trans (ih2 h (fun x hx => bounds x (l.mem_iff.mpr hx)))

end ViveProofs.Renderer.Views.Rectangle
