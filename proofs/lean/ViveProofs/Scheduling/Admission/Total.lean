-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Time

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Vive.Compiler.Correspondence.Tasks.History (hosted_log)
open Vive.Runtime.Service (RunOptions)
open Interleaving

private theorem maximum {α : Type} (xs : List α) (has : xs ≠ []) {p : α → Nat → Prop}
    (takes : ∀ x ∈ xs, ∃ k, p x k) : ∃ n, (∃ x ∈ xs, p x n) ∧ ∀ x ∈ xs, ∃ k ≤ n, p x k := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨m,ok⟩ := takes x List.mem_cons_self
    by_cases empty : xs = []
    · subst xs
      refine ⟨m,⟨x,List.mem_cons_self,ok⟩,?_⟩
      simp only [List.mem_singleton,forall_eq]
      exact ⟨m,Nat.le_refl _,ok⟩
    obtain ⟨n,⟨y,mem,r⟩,all⟩ := ih empty (fun _ h => takes _ (List.mem_cons_of_mem _ h))
    refine ⟨max n m,?_,?_⟩
    · by_cases cmp : n ≤ m
      · exact ⟨x,List.mem_cons_self,by rwa [Nat.max_eq_right cmp]⟩
      · exact ⟨y,List.mem_cons_of_mem _ mem,by rwa [Nat.max_eq_left (by omega)]⟩
    · intro z h
      rcases List.mem_cons.mp h with rfl | other
      · exact ⟨m,Nat.le_max_right _ _,ok⟩
      · obtain ⟨k,le,v⟩ := all z other
        exact ⟨k,Nat.le_trans le (Nat.le_max_left _ _),v⟩

namespace Catalog
variable (c : Catalog src compiled root target nominal) {id : Option String} {driver : Hosted.Driver σ}

theorem resolves (id_ : id ∈ c.choices) (inputs : aligned c.worker xs) (ok : c.assumptions xs mem)
    (r : Stops (c.run driver cfg policy host xs mem (choose id) ticks)) :
    Terminates src root policy (c.caseKeys id) xs mem := by
  obtain ⟨_,_,_,⟨_,_⟩,run⟩ := r
  obtain ⟨_,log⟩ := hosted_log run
  obtain ⟨⟨v,_,source,_⟩,_⟩ := Instance.observed (c.instances id id_) inputs (ok id id_) log (Mask.chosen c.closed log)
  exact ⟨v,_,source⟩

theorem Total.aligned {c : Catalog src compiled root target nominal} (h : c.Total policy xs mem) : aligned c.worker xs := by
  obtain ⟨_,_,_,found,ran⟩ := h [] (.inl rfl)
  rw [c.original.original] at found
  cases found
  exact Lexical.alignment c.original.lexical ran

/-- The maximum of the exact stopping times of the cases with
    one or zero denials. Each case is independent of tick order. -/
def Maximum (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) (n : Nat) :=
  (∃ id ∈ c.choices, c.Time id cfg policy xs mem n) ∧
    ∀ id ∈ c.choices, ∃ k ≤ n, c.Time id cfg policy xs mem k

theorem threshold (ok : c.assumptions xs mem) (total : c.Total policy xs mem) : ∃ n, c.Maximum cfg policy xs mem n :=
  maximum c.choices (List.cons_ne_nil _ _) (fun _ hit => c.turns hit ok (total _ (c.pattern hit)))

theorem enough (inputs : aligned c.worker xs) (max_ : c.Maximum cfg policy xs mem n) (long : n ≤ ticks.length) :
    Stops (c.run driver cfg policy host xs mem vote ticks) := by
  obtain ⟨id,hit,t,w,_,actual,replay⟩ := c.replay (cfg := cfg) (policy := policy) (mem := mem) (driver := driver)
    (host := host) (ticks := ticks) (vote := vote) inputs
  obtain ⟨k,le,time⟩ := max_.2 id hit
  obtain ⟨out,hs,bs,_,run⟩ := (time ticks).mpr (Nat.le_trans le long)
  have end_ := Mask.unmapped (Prod.mk.inj (Except.ok.inj (replay.symm.trans run))).1
  exact ⟨out,hs,bs,(w,host),end_ ▸ actual⟩

/-- For every shorter sequence of turns, the same fixed grant
    policy still has a live tree. Thus the bound is tight. -/
theorem worst (max_ : c.Maximum cfg policy xs mem n) :
    ∃ id ∈ c.choices, ∀ ticks, Stops (c.run driver cfg policy host xs mem (choose id) ticks) ↔ n ≤ ticks.length := by
  obtain ⟨id,member,time⟩ := max_.1
  exact ⟨id,member,fun ticks => c.frozen_iff.symm.trans (time ticks)⟩

theorem sharp (inputs : aligned c.worker xs) (max_ : c.Maximum cfg policy xs mem n) :
    ∀ ticks : List Nat, n ≤ ticks.length ↔ ∀ vote, Stops (c.run driver cfg policy host xs mem vote ticks) := by
  obtain ⟨_,_,time⟩ := c.worst (driver := driver) (host := host) max_
  exact fun ticks => ⟨fun le _ => c.enough inputs max_ le,fun all => (time ticks).mp (all _)⟩

def Uniform (driver : Hosted.Driver σ) (cfg : RunOptions) (policy : RunPolicy) (host : σ) (xs : Actuals) (mem : Memory) :=
  ∃ n, ∀ ticks : List Nat, n ≤ ticks.length ↔ ∀ vote, Stops (c.run driver cfg policy host xs mem vote ticks)

/-- Totality of every lexical admission pattern is equivalent
    to a sharp uniform termination threshold for all host
    decisions and worker schedules. -/
theorem total_iff (ok : c.assumptions xs mem) :
    c.Total policy xs mem ↔ aligned c.worker xs ∧ c.Uniform driver cfg policy host xs mem := by
  constructor
  · intro source
    obtain ⟨n,max_⟩ := c.threshold (cfg := cfg) ok source
    exact ⟨source.aligned,n,c.sharp source.aligned max_⟩
  · rintro ⟨inputs,n,time⟩ pat allowed
    obtain ⟨id,hit,rfl⟩ := c.pick allowed
    exact c.resolves hit inputs ok ((time (List.range n)).mp (by simp) (choose id))

end Catalog

end ViveProofs.Scheduling.Admission
