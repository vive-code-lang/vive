-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Rank

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

open Vive.Core.BitDemand (drain)
open SSA.WordFacts.Memo (Extends)

def step (c : Context) (d : Demand) (s : Cache) (v : SSA.Value) (tail : List SSA.Value) :=
  propagate c v {d with pending := tail} s

/-- Finite execution of the production worklist, counting popped
values (including repeated visits when new bits become demanded). -/
inductive Visits (c : Context) : Demand → Cache → Nat → Demand × Cache → Prop where
  | done : d.pending = [] → Visits c d s 0 (d,s)
  | next {d v tail s n out} : d.pending = v :: tail →
      Visits c (step c d s v tail).1 (step c d s v tail).2 n out → Visits c d s (n+1) out

theorem Visits.result (h : Visits c d s n out) : drain c d s = out := by
  induction h with
  | done empty => rw [drain,empty]
  | next work _ ih => rw [drain,work]; exact ih

theorem Visits.bound (h : Visits c d s n out) : n + rank c out.1 ≤ rank c d := by
  induction h with
  | done _ => simp
  | @next d v tail s _ _ pending _ ih =>
    have lt : rank c (step c d s v tail).1 < rank c d := decreases pending s
    omega

theorem terminates (c : Context) (d : Demand) (s : Cache) : ∃ n, Visits c d s n (drain c d s) := by
  rw [drain]
  cases pending : d.pending with
  | nil => exact ⟨0,.done pending⟩
  | cons v tail =>
    let t := step c d s v tail
    obtain ⟨n,trace⟩ := terminates c t.1 t.2
    exact ⟨n+1,.next pending trace⟩
termination_by rank c d
decreasing_by exact decreases pending s

theorem drain_iff : drain c d s = out ↔ ∃ n, Visits c d s n out := by
  constructor
  · rintro rfl; exact terminates c d s
  · rintro ⟨_,trace⟩; exact trace.result

theorem Visits.empty (h : Visits c d s n out) : out.1.pending = [] := by
  induction h <;> assumption

theorem step_eq (c d s v tail) : step c d s v tail =
    let q := requests c v (mask d v) s
    (perform {d with pending := tail} q.1,q.2) := propagate_eq ..

theorem Visits.growth (h : Visits c d s n out) : Grows d out.1 ∧ Extends s out.2 := by
  induction h with
  | done _ => exact ⟨.self,.self⟩
  | @next d v tail s _ _ _ _ ih =>
    rw [step_eq] at ih
    let rs := requests c v (mask d v) s
    have more : Grows d (perform {d with pending := tail} rs.1) := (Adds.perform {d with pending := tail} rs.1).more
    exact ⟨more.trans ih.1,((requests_replay c v (mask d v) s).1).trans ih.2⟩

end ViveProofs.Optimization.BitDemand.Worklist
