-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Removal

/-! The solver finds the greatest set of supported formals. A candidate
    set justifies each member by one rule with all premises in that
    set. This admits cycles and alternatives, including empty premises. -/
namespace ViveProofs.Inputs
open Vive.Core.FormalPlan

def Applies (rs : Rows) (p : Available) (i : Nat) := ∀ k, Needs rs i k → p k

def Justified (rs : Rows) (p : Available) := supports rs (Applies rs p)

def Candidate (rs : Rows) (p : Available) := ∀ k, p k → Justified rs p k

def Greatest (rs : Rows) (k : Edge) := ∃ p, Candidate rs p ∧ p k

theorem candidate (rs : Rows) : Candidate rs (Greatest rs) := by
  rintro k ⟨p,c,mem⟩
  obtain ⟨i,all,rule⟩ := c k mem
  exact ⟨i,fun x h => ⟨p,c,all x h⟩,rule⟩

theorem greatest_iff : Greatest rs k ↔ Justified rs (Greatest rs) k := by
  refine ⟨candidate rs k,fun good => ⟨Justified rs (Greatest rs),?_,good⟩⟩
  rintro _ ⟨i,all,rule⟩
  exact ⟨i,fun x h => candidate rs x (all x h),rule⟩

private structure Invariant (rs : Rows) (s : Frontier) : Prop extends Valid rs s where
  waiting : ∀ i, live s i → ∀ k, Needs rs i k → Enabled rs s k ∨ k ∈ s.pending
  intact : ∀ i, i < rs.size → Applies rs (Greatest rs) i → live s i

private theorem initial (h : Built g) : Invariant g.rules g.start :=
  ⟨h.valid,fun _ _ _ => waiting h,fun _ hi _ => by simp [live,Network.start,hi]⟩

private theorem Invariant.introduces (h : Invariant rs s) (want : Greatest rs k) : Enabled rs s k := by
  obtain ⟨i,ok,rule⟩ := candidate rs k want
  exact ⟨i,h.intact i rule.bound ok,rule⟩

def Solution (rs : Rows) (kept : Array Bool) :=
  kept.size = rs.size ∧ ∀ i, i < rs.size → (kept[i]! ↔ Applies rs (Greatest rs) i)

private theorem Invariant.finished (h : Invariant rs s) (done : s.pending = []) : Solution rs s.keep := by
  have permit : ∀ i, live s i → Applies rs (Enabled rs s) i := by
    intro i hi k edge
    simpa [done] using h.waiting i hi k edge
  have ok : Candidate rs (Enabled rs s) := by
    rintro k ⟨i,alive,rule⟩
    exact ⟨i,permit i alive,rule⟩
  refine ⟨h.size,fun i self => ⟨?_,fun a => (flag _ _).mpr (h.intact _ self a)⟩⟩
  exact fun on _ e => ⟨_,ok,permit _ ((flag _ _).mp on) _ e⟩

private theorem Invariant.advance (h : Invariant rs s) (head : s.pending = k::ks) (back : Back rs edges)
    (change : Removed rs {s with pending := ks} (edges.getD k []) t) : Invariant rs t := by
  have keep (i) : live t i ↔ live s i ∧ ¬Needs rs i k := by rw [change.kept,back]; rfl
  refine ⟨change.after,?_,?_⟩
  · intro i a j edge
    obtain ⟨old,no⟩ := (keep i).mp a
    rcases h.waiting i old j edge with present|todo
    · exact change.lost _ present
    · rw [head,List.mem_cons] at todo
      rcases todo with rfl|more
      · contradiction
      · exact .inr (change.later more)
  · intro i bound active
    apply (keep i).mpr
    refine ⟨h.intact i bound active,?_⟩
    exact fun e => h.absent k (by simp [head]) (h.introduces (active k e))

private theorem drives (back : Back rs edges) (ok : Invariant rs s) (ids : List Nat)
    (contains : Holds ids s) (limit : ids.length + s.pending.length ≤ n) :
    ∃ bits, propagate rs edges s = some bits ∧ Solution rs bits := by
  induction n generalizing ids s with
  | zero =>
    have done : s.pending = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨s.keep,by rw [propagate,done],ok.finished done⟩
  | succ n ih =>
    rw [propagate]
    cases e : s.pending
    · exact ⟨s.keep,rfl,ok.finished e⟩
    rename_i k rest
    let after := {s with pending := rest}
    have follow : Valid rs after :=
      ⟨ok.size,ok.count,fun q m => ok.absent q (by rw [e]; exact List.mem_cons_of_mem _ m)⟩
    have update := removed_list follow (edges.getD k [])
    have step := ok.advance e back update
    obtain ⟨rem,sub,bound⟩ := update.budget ids contains
    exact ih step rem sub (by
      rw [e,List.length_cons] at limit
      apply Nat.le_trans bound
      change ids.length + rest.length ≤ n
      omega)

/-- The reverse worklist terminates and keeps a rule iff all of its
    prerequisites belong to the greatest supported set. -/
theorem propagates (h : Built g) :
    ∃ bits, propagate g.rules g.dependents g.start = some bits ∧ Solution g.rules bits := by
  have enough : Holds (List.range g.rules.size) g.start := by
    intro i m
    rw [List.mem_range,←h.valid.size]
    exact (Array.getElem?_eq_some_iff.mp m).1
  exact drives h.back (initial h) _ enough (Nat.le_refl _)

end ViveProofs.Inputs
