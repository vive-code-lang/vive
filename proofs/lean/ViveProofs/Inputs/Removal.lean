-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Network

/-! Invalidating rules removes their support from the count table.
    The worklist gains a formal exactly when its last rule disappears.
    Pending formals plus live rules bound the remaining work. -/
namespace ViveProofs.Inputs
open Vive.Core.FormalPlan

structure Valid (rs : Rows) (s : Frontier) : Prop where
  size : s.keep.size = rs.size
  count : Counted rs (live s) s.counts
  absent : ∀ k ∈ s.pending, ¬Enabled rs s k

theorem Built.valid (h : Built g) : Valid g.rules g.start :=
  ⟨by simp [Network.start],h.count.start,fun _ => pending h⟩

def Holds (xs : List Nat) (s : Frontier) := ∀ i, live s i → i ∈ xs

structure Removed (rs : Rows) (s : Frontier) (xs : List Nat) (t : Frontier) : Prop where
  after : Valid rs t
  kept : ∀ i, live t i ↔ live s i ∧ i ∉ xs
  later : s.pending ⊆ t.pending
  lost : ∀ k, Enabled rs s k → Enabled rs t k ∨ k ∈ t.pending
  budget : ∀ ids, Holds ids s → ∃ rem, Holds rem t ∧ rem.length + t.pending.length ≤ ids.length + s.pending.length

theorem Removed.weaken (h : Removed rs s xs t) (m : Enabled rs t k) : Enabled rs s k := by
  obtain ⟨i,x,a⟩ := m
  exact ⟨i,((h.kept i).mp x).1,a⟩

private theorem skip (h : Valid rs s) (off : ∀ i ∈ xs, ¬live s i) : Removed rs s xs s :=
  ⟨h,fun i => ⟨fun m => ⟨m,fun v => off i v m⟩,And.left⟩,fun {_} m => m,fun _ => Or.inl,
    fun ids m => ⟨ids,m,Nat.le_refl _⟩⟩

private theorem then_ (a : Removed rs s xs t) (b : Removed rs t ys v) : Removed rs s (xs ++ ys) v := by
  refine ⟨b.after,fun i => ?_,fun {_} m => b.later (a.later m),?_,?_⟩
  · rw [b.kept,a.kept,List.mem_append,and_assoc,not_or]
  · intro k m
    exact (a.lost k m).elim (b.lost k) (fun h => .inr (b.later h))
  · intro ids m
    obtain ⟨u,n,x⟩ := a.budget ids m
    obtain ⟨w,k,y⟩ := b.budget u n
    exact ⟨w,k,Nat.le_trans y x⟩

theorem flag (mask : Array Bool) (i : Nat) : mask[i]! ↔ mask[i]? = some true := by
  by_cases b : i < mask.size
  · rw [getElem!_pos mask i b]; simp [b]
  · rw [getElem!_neg mask i b,getElem?_neg mask i b]; decide

private theorem read_count (m : Counts) (k : Edge) : m[k]! = m.getD k 0 := by
  rw [Std.HashMap.getElem!_eq_get!_getElem?,Std.HashMap.getD_eq_getD_getElem?]
  cases m[k]? <;> rfl

private theorem removed (ok : Valid rs s) (i) : Removed rs s [i] (invalidate rs s i) := by
  by_cases hit : live s i
  case neg =>
    have off : ¬s.keep[i]! := mt (flag _ _).mp hit
    simp only [invalidate,off,Bool.false_eq_true,if_false]
    exact skip ok (by simpa using hit)
  have bit := (flag _ _).mpr hit
  have at_ := (Array.getElem?_eq_some_iff.mp hit).1
  have bound : i < rs.size := ok.size ▸ at_
  let k := rs[i]!.1
  let left := s.counts.getD k 0 - 1
  let t : Frontier := ⟨s.keep.set! i false,s.counts.insert k left,if left == 0 then k :: s.pending else s.pending⟩
  have changed : invalidate rs s i = t := by simp only [invalidate,if_pos bit,read_count]; rfl
  rw [changed]
  have pos : Produces rs i k := ⟨rs[i]!.2,by simp [k,bound,getElem!_pos rs i bound]⟩
  have keep : ∀ j, live t j ↔ j ≠ i ∧ live s j := by
    intro j
    simp only [t,live,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,if_pos at_]
    by_cases eq : i = j
    · simp [eq]
    · simp [eq,Ne.symm eq]
  have count : Counted rs (live t) t.counts := ok.count.erase hit pos keep
  have able : Enabled rs t k ↔ left ≠ 0 := by
    exact count.present.symm.trans (by simp [t])
  have mem : ∀ n, n ∈ t.pending ↔ (n = k ∧ left = 0) ∨ n ∈ s.pending := by
    intro n
    by_cases eq : left = 0 <;> simp [t,eq]
  have invalid n (take : n ∈ t.pending) : ¬Enabled rs t n := by
    rcases (mem n).mp take with ⟨rfl,a⟩|m
    · simp [able,a]
    · rintro ⟨j,l,p⟩; exact ok.absent _ m ⟨j,((keep j).mp l).2,p⟩
  have state : Valid rs t := ⟨by simp [t,Array.set!_eq_setIfInBounds,ok.size],count,invalid⟩
  refine ⟨state,by simp [keep,and_comm],fun {_} h => (mem _).mpr (.inr h),?_,?_⟩
  · rintro n ⟨j,l,p⟩
    by_cases eq : j = i
    · subst j; rw [p.unique pos]
      by_cases e : left = 0
      · exact .inr ((mem _).mpr (.inl ⟨rfl,e⟩))
      · exact .inl (able.mpr e)
    · exact .inl ⟨j,(keep j).mpr ⟨eq,l⟩,p⟩
  · intro ids enough
    have found := enough _ hit
    have good : Holds (ids.erase i) t := by
      intro j live_
      obtain ⟨ne,old⟩ := (keep j).mp live_
      exact (List.mem_erase_of_ne ne).mpr (enough _ old)
    refine ⟨_,good,?_⟩
    rw [List.length_erase_of_mem found]
    have pos := List.length_pos_of_mem found
    simp only [t]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem removed_list (ok : Valid rs s) (ids : List Nat) : Removed rs s ids (ids.foldl (invalidate rs) s) := by
  induction ids generalizing s with
  | nil => exact skip ok (by simp)
  | cons i rest ih =>
    have m := removed ok i
    exact then_ m (ih m.after)

end ViveProofs.Inputs
