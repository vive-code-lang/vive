-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Propagation
import ViveProofs.Cost.Worklist

/-! Count work done by the production finite-height solver. It can
    schedule one site more than once in a batch. The potential pays
    for every occurrence in the next batch, so the bound includes those
    duplicates and the entire final batch even on rejection. -/
namespace ViveProofs.Cost.Propagation

open Vive.Analysis
open Vive.Analysis.Propagation

variable {α ι ε : Type} {g : Rules α ι ε} {code : Array ι}

/-- Keep the data returned by the reader, including its diagnostic. -/
def answer {yes : α → Prop} : Decision ε yes no → Except ε α
  | .found x _ => .ok x
  | .failed why _ => .error why

def requests (g : Rules α ι ε) (code : Array ι) (w : Work α) :=
  w.changed.flatMap (issue g code w.table)

/-- The total number of `issue` calls across the listed batches. -/
def sites (history : List (Work α)) := Worklist.weight (fun w => w.changed.length) history

/-- Successor demands materialized for `scan`, including the unconsumed
    tail if two contexts cannot merge. -/
def generated (g : Rules α ι ε) (code : Array ι) (history : List (Work α)) :=
  Worklist.weight (fun w => (requests g code w).length) history

variable [DecidableEq α]

def round (g : Rules α ι ε) (code : Array ι) (w : Work α) :=
  answer (scan g w.table (requests g code w))

/-- The arguments of each recursive call to `solve` in order. The history
    exists in the proof. The executable keeps its current table and queue. -/
inductive Trace (g : Rules α ι ε) (code : Array ι) :
    Work α → List (Work α) → Except ε (Table α) → Prop where
  | rejected (ran : round g code w = .error why) : Trace g code w [w] (.error why)
  | fixed (ran : round g code w = .ok u) (done : u.changed = []) : Trace g code w [w] (.ok u.table)
  | next (ran : round g code w = .ok u) (more : u.changed ≠ []) (tail : Trace g code u rest result) :
      Trace g code w (w :: rest) result

private theorem solve_trace {goal : Table α → Prop} (g : Rules α ι ε) (code : Array ι) (a : Table α) (work : List Nat)
    (ready : Pending g code a work) (rest : ∀ t, goal t ↔ Saturates g code a t) :
    ∃ history, Trace g code ⟨a,work⟩ history (answer (solve g code a work ready rest)) := by
  fun_induction solve <;> rw [solve]
  · rename_i why no failed
    simp only [failed,answer]
    exact ⟨_,.rejected (by simp [round,requests,failed,answer])⟩
  · rename_i w batch hit layer next done
    simp only [hit,done,dite_true,answer]
    exact ⟨_,.fixed (by simp [round,requests,hit,answer]) done⟩
  · rename_i w batch hit layer next more diff ih
    simp only [hit,more,dite_false]
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.next (by simp [round,requests,hit,answer]) more tail⟩

def first (g : Rules α ι ε) (code : Array ι) : Work α := ⟨start g code,[0]⟩

theorem infer_trace (g : Rules α ι ε) (code : Array ι) :
    ∃ history, Trace g code (first g code) history (answer (infer g code)) :=
  solve_trace g code _ _ _ _

private theorem completed (ran : round g code w = .ok u) : Batch g w.table (requests g code w) u := by
  unfold round at ran
  cases hit : scan g w.table (requests g code w) with
  | failed _ _ => simp [hit,answer] at ran
  | found v batch =>
    simp [hit,answer] at ran
    exact ran ▸ batch

/-- Every occurrence scheduled after the first batch consumes at least
    one unit of rank in the table that issued it. -/
theorem Trace.sites_le (run : Trace g code w history result) :
    sites history ≤ w.changed.length + (tables g).rank w.table := by
  induction run with
  | rejected | fixed => simp [sites]
  | next hit _ _ ih =>
    have h := (completed hit).charge
    simp only [sites,Worklist.weight_cons] at ih ⊢
    omega

theorem Trace.rounds_le (run : Trace g code w history result) (initial : w.changed ≠ []) :
    history.length ≤ sites history := by
  induction run with
  | rejected | fixed => simpa [sites] using List.length_pos_iff.mpr initial
  | next _ more _ ih =>
    have pos := List.length_pos_iff.mpr initial
    specialize ih more
    simp only [List.length_cons,sites,Worklist.weight_cons] at ih ⊢
    omega

theorem Trace.includes (run : Trace g code w history result) :
    ∀ u ∈ history, (tables g).le w.table u.table := by
  induction run with
  | rejected | fixed => simp only [List.forall_mem_singleton]; exact (tables g).refl _
  | next hit _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨(tables g).refl _,fun u hu =>
      (tables g).trans (completed hit).covers.1 (ih u hu)⟩

/-- The work schedule and final answer are determined by the input. -/
theorem Trace.unique (h : Trace g code w xs result) (k : Trace g code w ys other) :
    xs = ys ∧ result = other := by
  induction h generalizing ys other <;> cases k <;> simp_all
  rename_i ih _ tail
  exact ih tail

theorem infer_iff (g : Rules α ι ε) (code : Array ι) (result : Except ε (Table α)) :
    answer (infer g code) = result ↔ ∃ history, Trace g code (first g code) history result := by
  obtain ⟨xs,h⟩ := infer_trace g code
  exact ⟨fun eq => ⟨xs,eq ▸ h⟩,fun ⟨_,k⟩ => (h.unique k).2⟩

def Arity (g : Rules α ι ε) (n : Nat) :=
  ∀ pc x ins, (g.demands pc x ins).length ≤ n

omit [DecidableEq α] in
private theorem requests_le (bound : Arity g n) (w : Work α) :
    (requests g code w).length ≤ w.changed.length * n := by
  have local_ : ∀ pc, (issue g code w.table pc).length ≤ n := by
    intro pc
    unfold issue
    split
    · apply bound
    · simp
  unfold requests
  induction w.changed with
  | nil => simp
  | cons pc rest ih =>
    simpa [List.flatMap_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (local_ pc) ih

omit [DecidableEq α] in
theorem generated_le (bound : Arity g n) (history : List (Work α)) :
    generated g code history ≤ sites history * n := by
  induction history with
  | nil => simp [generated,sites]
  | cons init rest ih =>
    simpa [generated,sites,Nat.add_mul] using Nat.add_le_add (requests_le (code := code) bound init) ih

omit [DecidableEq α] in
private theorem rank_replicate (d : Domain (Option α)) (i n : Nat) :
    Domain.weight (fun _ => d) i (List.replicate n none) = n * d.rank none := by
  induction n generalizing i with
  | zero => simp [Domain.weight]
  | succ k ih => simp [List.replicate_succ,Domain.weight,ih,Nat.succ_mul,Nat.add_comm]

/-- One unit of rank per occurrence in the pending list, including
    the initial request for site zero even in an empty program. -/
def potential (g : Rules α ι ε) (n : Nat) :=
  if n = 0 then 1 else 1 + g.domain.rank (some g.initial) + (n-1) * g.domain.rank none

omit [DecidableEq α] in
theorem potential_eq (g : Rules α ι ε) (code : Array ι) :
    1 + (tables g).rank (start g code) = potential g code.size := by
  unfold tables Domain.arrays start potential
  simp only [Array.toList_setIfInBounds,Array.toList_replicate]
  cases code.size <;> simp [List.replicate_succ,Domain.weight,rank_replicate,Nat.add_assoc]

omit [DecidableEq α] in
theorem potential_le (initial : g.domain.le none (some g.initial)) (n : Nat) :
    potential g n ≤ max 1 (n * g.domain.rank none) := by
  have lt := (g.domain.growth initial).resolve_left (by simp)
  cases n with
  | zero => simp [potential]
  | succ n => simp [potential,Nat.succ_mul]; omega

/-- A batch table has one cell per instruction. Over the entire run,
    `budget` bounds calls to `issue`, and `budget * arity` bounds the
    length of all the demand lists passed to successful or failing scans. -/
structure Bounded (g : Rules α ι ε) (code : Array ι) (ws : List (Work α)) (budget arity : Nat) : Prop where
  rounds : ws.length ≤ sites ws
  visits : sites ws ≤ budget
  edges : generated g code ws ≤ budget * arity
  width : ∀ w ∈ ws, w.table.size = code.size

theorem bounded (arity : Arity g n) (cost : potential g code.size ≤ budget) :
    ∃ history, Trace g code (first g code) history (answer (infer g code)) ∧
      Bounded g code history budget n := by
  obtain ⟨ws,run⟩ := infer_trace g code
  have visits := run.sites_le
  simp only [first,List.length_singleton,potential_eq] at visits
  have total := Nat.le_trans visits cost
  refine ⟨ws,run,run.rounds_le (by simp [first]),total,?_,?_⟩
  · exact Nat.le_trans (generated_le arity ws) (Nat.mul_le_mul_right n total)
  intro w hw
  have eq := ((Domain.arrays_iff _).mp (run.includes w hw)).1.symm
  simpa [first,start] using eq

end ViveProofs.Cost.Propagation
