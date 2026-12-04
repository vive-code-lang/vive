-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Postorder.Counts
import ViveProofs.Cost.Worklist.Attempt

/-! Counts determined by the emitted postorder on success, with finite input bounds for both success and refusal. -/
namespace ViveProofs.Cost.Postorder

open Vive.Analysis.Postorder

open Worklist (weight degree growth)
open Vive.Analysis.Reachable (reachableFromRoots reachableFromRoots_exact)

variable {α : Type} [BEq α] [Hashable α] {next : Lookup α}

private theorem Run.order (r : Run next todo st f a acc c out w) (ok : out = .ok (nodes,b)) :
    (acc.toList ++ (st.map Prod.fst ++ w.reads)).Perm nodes := by
  induction r with
  | finish => cases ok; simp
  | emit _ ih => simpa [Work.emit] using ih ok
  | reuse _ _ ih | cycle _ _ _ ih => exact ih ok
  | @open_ x _ _ st _ result _ _ w _ _ _ _ _ ih =>
    have swap_ : (st.map Prod.fst ++ x :: w.reads).Perm (x :: (st.map Prod.fst ++ w.reads)) := List.perm_middle
    exact (List.Perm.append_left result.toList swap_).trans (ih ok)
  | fail _ _ _ => contradiction

omit [BEq α] [Hashable α] in
private theorem equal (f : α → Nat) (h : xs.Perm ys) : weight f xs = weight f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [Worklist.weight_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

variable [LawfulBEq α]

/-- The traversal’s exact counts on success, expressed in terms
    of the returned dependency inventory. -/
structure Exact (roots : List α) (next : Lookup α) (nodes : List α) (w : Work α) : Prop where
  order : w.reads.Perm nodes
  pops : w.pops = roots.length + weight (degree next) nodes
  emits : w.emits = nodes.length
  depth : w.depth ≤ nodes.length
  pending : w.pending ≤ roots.length + weight (growth next) nodes

omit [LawfulBEq α] in
theorem success (ok : ofRoots roots next = .ok (nodes,b)) :
    ∃ w, Read roots next (.ok (nodes,b)) w ∧ Exact roots next nodes w := by
  obtain ⟨w,read_⟩ := counted (completed ok)
  have order : w.reads.Perm nodes := read_.order rfl
  obtain ⟨pops,emits,size⟩ := read_.complete rfl
  obtain ⟨_,_,depth,pending⟩ := read_.limits
  simp only [waiting,List.flatMap_nil,List.length_nil,Nat.zero_add,Nat.add_zero,
    order.length_eq,equal _ order] at pops emits depth pending
  exact ⟨w,read_,order,pops,emits,depth,pending⟩

/-- Failure is a sink. Each successful expansion stays in this finite universe. -/
def Covered (roots : List α) (next : Lookup α) (xs : List α) :=
  roots ⊆ xs ∧ ∀ i ∈ xs, ∀ cs, next i = .ok cs → cs ⊆ xs

theorem total (support : Covered roots next xs) : ∃ w, Read roots next (ofRoots roots next) w := by
  obtain ⟨order,usage,h⟩ := Worklist.finite_attempt xs support.1 support.2
  cases e : reachableFromRoots roots next with
  | ok reached =>
    obtain ⟨_,seen,closed⟩ := reachableFromRoots_exact e
    obtain ⟨out,flag,done⟩ := admits.mpr ⟨reached,fun _ m=>(seen _).mpr (.root m),closed⟩
    rw [done]
    exact counted (completed done)
  | error _ =>
    rw [e] at h
    obtain ⟨_,err⟩ := h.evidence
    rw [refusal err]
    exact counted (refused err)

structure Budget (roots : List α) (next : Lookup α) (xs : List α) (w : Work α) : Prop where
  once : w.reads.Nodup
  included : w.reads ⊆ xs
  lookups : w.reads.length ≤ xs.length
  pops : w.pops ≤ roots.length + weight (degree next) xs
  emits : w.emits ≤ xs.length
  depth : w.depth ≤ xs.length
  pending : w.pending ≤ roots.length + weight (growth next) xs

theorem bounded (s : Covered roots next xs) :
    ∃ w, Read roots next (ofRoots roots next) w ∧ Budget roots next xs w := by
  obtain ⟨w,run⟩ := total s
  have unique := run.once
  have ok : w.reads ⊆ xs := fun _ m=>run.inside (P:=(· ∈ xs)) (fun _ h=>s.1 h) (by simp) (fun t m _ h _ q=>s.2 t m _ h q) _ m
  have paid (f : α → Nat) := Worklist.within (f:=f) unique (fun _ h _=>ok h)
  have count := paid (fun _=>1)
  have bill := paid (degree next)
  have extra := paid (growth next)
  simp only [Worklist.weight_one] at count
  obtain ⟨pops,emits,depth,pending⟩ := run.limits
  simp only [waiting,List.flatMap_nil,List.length_nil,Nat.zero_add,Nat.add_zero] at pops emits depth pending
  exact ⟨w,run,unique,ok,count,by omega,by omega,by omega,by omega⟩

end ViveProofs.Cost.Postorder
