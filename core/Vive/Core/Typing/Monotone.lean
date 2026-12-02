-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Contexts

/-! Explicit weakening respects all Core transfers, including the closure
    of returned windows through a group of retiring loans. -/
namespace Vive.Core.Typing

private theorem mem_erase {i : Nat} (xs acc : List Nat) :
    i ∈ List.eraseDups.loop xs acc ↔ i ∈ xs ∨ i ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons a xs ih =>
    simp only [List.eraseDups.loop]
    cases found : acc.elem a
    · simp [ih,or_assoc,or_left_comm]
    have member : a ∈ acc := by simpa using found
    simp only [ih]
    by_cases eq : i = a <;> simp [eq,member]

private theorem survives (outside : i ∉ ending) : remaining f ending depth i = [i] := by
  cases depth <;> simp [remaining,outside]

private theorem some_survive (f ending) (depth i : Nat) : ∃ j, j ∈ remaining f ending depth i := by
  induction depth generalizing i with
  | zero => exact ⟨i,by simp [remaining]⟩
  | succ d ih =>
    simp only [remaining]
    split
    · rename_i nonempty
      cases h : (f[i]?.getD .vacant).parents with
      | nil => simp [h] at nonempty
      | cons x _ => obtain ⟨j,hj⟩ := ih x; exact ⟨j,List.mem_flatMap.mpr ⟨x,by simp,hj⟩⟩
    · exact ⟨i,by simp⟩

private theorem remaining_sub (h : Fits g a b) (depth i : Nat) :
    remaining a ending depth i ⊆ remaining b ending depth i := by
  induction depth generalizing i with
  | zero => simp [remaining]
  | succ d ih =>
    have cell := h.get i
    have nil := States.empty cell
    have ps := States.parents cell
    simp only [remaining,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff]
    by_cases follow : i ∈ ending ∧ (a[i]?.getD .vacant).parents ≠ []
    · simp [follow.1,follow.2,mt nil.mpr follow.2]
      intro x hx
      obtain ⟨k,hk,hit⟩ := List.mem_flatMap.mp hx
      exact List.mem_flatMap.mpr ⟨k,ps hk,ih k hit⟩
    by_cases inside : i ∈ ending
    · have no : (a[i]?.getD .vacant).parents = [] := by simpa [inside] using follow
      simp [no,nil.mp no]
    simp [inside]

private def active (f : Frame) (ending : List Nat) (i : Nat) :=
  (f[i]?.getD .vacant).parents.any ending.contains

private theorem promoted (hit : active f ending i) :
    unprojected (promote f ending i) ∧ ∀ p, p ∈ (promote f ending i).parents ↔
      ∃ j ∈ (f[i]?.getD .vacant).parents, p ∈ remaining f ending ending.length j := by
  let ps := (f[i]?.getD .vacant).parents.flatMap (remaining f ending ending.length)
  obtain ⟨j,now,_⟩ := List.any_eq_true.mp hit
  obtain ⟨k,hk⟩ := some_survive f ending ending.length j
  have one : k ∈ ps := List.mem_flatMap.mpr ⟨j,now,hk⟩
  have present : ∀ x, x ∈ ps.eraseDups ↔ x ∈ ps := by simp [List.eraseDups,mem_erase]
  cases dups : ps.eraseDups with
  | nil => have := (present k).mpr one; simp [dups] at this
  | cons first rest =>
    have result : promote f ending i = .fromOrigins first rest := by
      simp only [active] at hit
      unfold ps at dups
      simp only [promote,hit,if_true,dups]
    rw [result]
    refine ⟨by cases rest <;> rfl,fun p => ?_⟩
    have eq : (SlotState.fromOrigins first rest).parents = first :: rest := by cases rest <;> rfl
    rw [eq,← dups,present,List.mem_flatMap]

private theorem inactive (off : ¬active f ending i) : promote f ending i = (f[i]?.getD .vacant) := by
  unfold active at off; simp only [promote,if_neg off]

private theorem promote_weaker (h : Fits g a b) (loan : (g.slot i).ty.isLoan) :
    Weakens (g.slot i) (promote a ending i) (promote b ending i) := by
  have cell := h.get i
  have sub := States.parents cell
  by_cases x : active a ending i
  · have y : active b ending i := by
      obtain ⟨j,hj,stop⟩ := List.any_eq_true.mp x
      exact List.any_eq_true.mpr ⟨j,sub hj,stop⟩
    obtain ⟨r,fromA⟩ := promoted x
    obtain ⟨s,fromB⟩ := promoted y
    refine .inr (.inr ⟨States.unprojected_reader r,loan,s,?_⟩)
    intro p hit
    obtain ⟨j,hj,inside⟩ := (fromA p).mp hit
    exact (fromB p).mpr ⟨j,sub hj,remaining_sub h _ _ inside⟩
  rw [inactive x]
  by_cases y : active b ending i
  · have r : reader (a[i]?.getD .vacant) := by
      rcases cell with same | ⟨_,bad,_⟩ | ⟨read,_⟩
      · exact (x (by simpa [active,same] using y)).elim
      · simp [active,bad,SlotState.parents] at y
      · exact read
    obtain ⟨s,fromB⟩ := promoted y
    refine .inr (.inr ⟨r,loan,s,?_⟩)
    intro p hit
    have no : p ∉ ending := fun mem => x (List.any_eq_true.mpr ⟨p,hit,List.contains_iff_mem.mpr mem⟩)
    exact (fromB p).mpr ⟨p,sub hit,by rw [survives no]; simp⟩
  rw [inactive y]; exact cell

private theorem write (h : Fits g a b) (v : Weakens (g.slot i) x y) :
    Fits g (a.setIfInBounds i x) (b.setIfInBounds i y) := by
  refine ⟨by simp [h.1],by simp [h.2.1],?_⟩
  intro j mem
  simp only [Array.getElem?_setIfInBounds,h.1,h.2.1]
  by_cases same : i = j
  · subst j; simpa [List.mem_range.mp mem] using v
  simpa [same] using h.get j

private theorem returned (m : i ∈ returnedWindows g) : (g.slot i).ty.isLoan := by
  have win := (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1
  change (g.ty i).isLoan = true
  cases h : g.ty i <;> simp_all [Ty.isWindow,Ty.isTypedView,Ty.isByteView,Ty.isLoan]

private theorem retire_all (h : Fits g a b) (cur : Fits g x y) (mem : ids ⊆ returnedWindows g) :
    let update := fun frame (out : Frame) i => out.setIfInBounds i (promote frame ending i)
    Fits g (ids.foldl (update a) x) (ids.foldl (update b) y) := by
  induction ids generalizing x y with
  | nil => exact cur
  | cons i rest ih =>
    exact ih (write cur (promote_weaker h (returned (mem List.mem_cons_self)))) (fun _ hj => mem (.tail _ hj))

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

def Weaker (g : Env) (a b : Point) : Prop :=
  Fits g a.frame b.frame ∧ (b.vacancy = none ∨ b.vacancy = a.vacancy)

theorem Weaker.trans (h : Weaker g a b) (k : Weaker g b c) : Weaker g a c := by
  refine ⟨⟨h.1.1,k.1.2.1,fun i _ => States.compose (h.1.get i) (k.1.get i)⟩,?_⟩
  rcases k.2 with empty | eq
  · exact .inl empty
  rw [eq]; exact h.2

private theorem fact_weaker (h : y = none ∨ y = x) :
    (VacantSuffix.effect y ok op plan).join = none ∨
    (VacantSuffix.effect y ok op plan).join = (VacantSuffix.effect x ok op plan).join := by
  rcases h with rfl | rfl
  · unfold VacantSuffix.effect
    split
    · exact .inr rfl
    · exact .inl rfl
    · exact .inl rfl
  · exact .inr rfl

private theorem refuses_weaker (h : Weaker g a b) (can : refuses g pc a op) : refuses g pc b op := by
  unfold refuses at *
  split <;> simp_all
  rcases h.2 with eq | eq <;> simp_all [VacantSuffix.put?]

private theorem advance_weaker (h : Weaker g a b) (op : Op) (ok : Bool) :
    Weaker g (advance g a op ok) (advance g b op ok) := by
  have before := h.1.retired op
  refine ⟨?_,fact_weaker h.2⟩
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
