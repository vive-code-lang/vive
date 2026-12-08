-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.RebasePaths
import Vive.Core.Typing.Contexts

/-! Explicit weakening respects all Core transfers, including the closure
    of named windows through a group of retiring loans. -/
namespace Vive.Core.Typing

theorem Fits.widens (h : Fits g a b) : WindowOrigins.Widens a b :=
  ⟨fun i => States.parents (h.get i)⟩

theorem promoted (hit : WindowOrigins.active f ending i) :
    unprojected (promote f ending i) ∧ (promote f ending i).parents = WindowOrigins.sources f ending i := by
  simp only [promote,WindowOrigins.update,hit,if_true]
  cases WindowOrigins.sources f ending i
  · exact ⟨rfl,rfl⟩
  rename_i first rest
  cases rest <;> exact ⟨rfl,rfl⟩

theorem inactive (off : ¬WindowOrigins.active f ending i) : promote f ending i = f[i]?.getD .vacant := by
  simp [promote,WindowOrigins.update,off]

theorem active_of_fits (fit : Fits g a b) (on : WindowOrigins.active a ends i) :
    WindowOrigins.active b ends i := by
  obtain ⟨rd,parent,kept⟩ := WindowOrigins.active_iff.mp on
  obtain ⟨j,hj,stop⟩ := List.any_eq_true.mp parent
  refine WindowOrigins.active_iff.mpr ⟨?_,List.any_eq_true.mpr ⟨j,fit.widens.sub i hj,stop⟩,kept⟩
  rcases fit.get i with eq | ⟨_,_,empty⟩ | ⟨_,_,u,_⟩
  · rwa [eq] at rd
  · simp [WindowOrigins.parents,empty] at hj
  exact States.unprojected_reader u

theorem promote_weaker (h : Fits g a b) (loan : (g.slot i).ty.isLoan) :
    Weakens (g.slot i) (promote a ending i) (promote b ending i) := by
  have cell := h.get i
  have sub := States.parents cell
  by_cases x : WindowOrigins.active a ending i
  · have y := active_of_fits h x
    obtain ⟨r,fromA⟩ := promoted x
    obtain ⟨s,fromB⟩ := promoted y
    refine .inr (.inr ⟨States.unprojected_reader r,loan,s,?_⟩)
    rw [fromA,fromB]
    exact h.widens.sources
  rw [inactive x]
  by_cases y : WindowOrigins.active b ending i
  · have r : reader (a[i]?.getD .vacant) := by
      rcases cell with same | ⟨_,bad,_⟩ | ⟨read,_⟩
      · exact (x (by simpa [WindowOrigins.active,WindowOrigins.parents,same] using y)).elim
      · simp [WindowOrigins.active,WindowOrigins.parents,bad,SlotState.parents] at y
      · exact read
    obtain ⟨s,fromB⟩ := promoted y
    refine .inr (.inr ⟨r,loan,s,?_⟩)
    intro p hit
    have no : p ∉ ending := fun mem => x (WindowOrigins.active_iff.mpr
      ⟨r,List.any_eq_true.mpr ⟨p,hit,List.contains_iff_mem.mpr mem⟩,(WindowOrigins.active_iff.mp y).2.2⟩)
    rw [fromB]
    exact WindowOrigins.external (sub hit) no
  rw [inactive y]
  exact cell

private theorem write (h : Fits g a b) (v : Weakens (g.slot i) x y) :
    Fits g (a.setIfInBounds i x) (b.setIfInBounds i y) := by
  refine ⟨by simp [h.1],by simp [h.2.1],?_⟩
  intro j mem
  simp only [Array.getElem?_setIfInBounds,h.1,h.2.1]
  by_cases same : i = j
  · subst j; simpa [List.mem_range.mp mem] using v
  simpa [same] using h.get j

theorem returned_loan (m : i ∈ returnedWindows g) : (g.slot i).ty.isLoan := by
  have win := (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1
  change (g.ty i).isLoan = true
  cases h : g.ty i <;> simp_all [Ty.isWindow,Ty.isTypedView,Ty.isByteView,Ty.isLoan]

private theorem retire_all (h : Fits g a b) (cur : Fits g x y) (mem : ids ⊆ returnedWindows g) :
    let update := fun frame (out : Frame) i => out.setIfInBounds i (promote frame ending i)
    Fits g (ids.foldl (update a) x) (ids.foldl (update b) y) := by
  induction ids generalizing x y with
  | nil => exact cur
  | cons i rest ih =>
    exact ih (write cur (promote_weaker h (returned_loan (mem List.mem_cons_self)))) (fun _ hj => mem (.tail _ hj))

theorem Fits.retired (h : Fits g a b) (op : Op) : Fits g (retire g a op) (retire g b op) := by
  simp only [retire]
  split
  · exact h
  exact retire_all h h (by simp)

private theorem write_all (xs : List (Nat × SlotState)) (h : Fits g a b) :
    let save := fun (f : Frame) v => f.setIfInBounds v.1 v.2
    Fits g (xs.foldl save a) (xs.foldl save b) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (write h (.inl rfl))

theorem Fits.refl (width : s.size = g.slots.size) : Fits g s s :=
  ⟨width,width,fun _ _ => .inl rfl⟩

theorem Fits.trans (left : Fits g a b) (right : Fits g b c) : Fits g a c :=
  ⟨left.1,right.2.1,fun i _ => States.compose (left.get i) (right.get i)⟩

def Weaker (g : Env) (a b : Point) : Prop :=
  Fits g a.frame b.frame ∧ (b.vacancy = none ∨ b.vacancy = a.vacancy)

theorem Weaker.trans (h : Weaker g a b) (k : Weaker g b c) : Weaker g a c := by
  refine ⟨h.1.trans k.1,?_⟩
  rcases k.2 with empty | eq
  · exact .inl empty
  rw [eq]; exact h.2

private theorem refuses_weaker (h : Weaker g a b) (can : refuses g pc a op) : refuses g pc b op := by
  unfold refuses at *
  rcases h.2 with eq | eq <;> simp_all [VacantSuffix.put?]

private theorem advance_weaker (h : Weaker g a b) (op : Op) (ok : Bool) :
    Weaker g (advance g a op ok) (advance g b op ok) := by
  have before := h.1.retired op
  refine ⟨?_,VacantSuffix.fact_weaker h.2⟩
  simp only [advance,result,before.writes]
  exact write_all _ before

/-- Every possible exit remains possible after weakening. Forgetting a
    sparse vacancy can add an edge, but cannot remove one. -/
theorem Next.weaker (edge : Next g pc a ins k s) (h : Weaker g a b) :
    ∃ t, Next g pc b ins k t ∧ Weaker g s t := by
  cases edge with
  | jump => exact ⟨_,.jump,h⟩
  | success => exact ⟨_,.success,advance_weaker h _ _⟩
  | refusal can => exact ⟨_,.refusal (refuses_weaker h can),advance_weaker h _ _⟩
  | preflight win => exact ⟨_,.preflight win,h⟩

end Vive.Core.Typing
