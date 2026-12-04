-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Domain
import ViveProofs.Optimization.BitDemand.Worklist.Updates

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

noncomputable section

private def positions (vs : List SSA.Value) := vs.flatMap fun v => (List.range 64).map (v,·)

private def missing (d : Demand) : List (SSA.Value × Nat) → Nat
  | [] => 0
  | p :: ps => if bit (mask d p.1) p.2 then missing d ps else missing d ps + 1

private theorem count (h : Grows d e) (ps : List (SSA.Value × Nat)) : missing e ps ≤ missing d ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [missing,missing]
    by_cases hit : bit (mask d p.1) p.2
    · simp [hit,(h p.1).at hit,ih]
    · simp only [if_neg hit]
      split <;> omega

private theorem fewer (h : Grows d e) (mem : (v,i) ∈ ps) (set : bit (mask e v) i) (unset : bit (mask d v) i = false) :
    missing e ps < missing d ps := by
  induction mem with
  | head ps => simpa [missing,set,unset] using Nat.lt_succ_of_le (count h ps)
  | tail p m ih =>
    rw [missing,missing]
    by_cases hit : bit (mask d p.1) p.2
    · simp [hit,(h p.1).at hit,ih]
    · simp only [if_neg hit]
      split <;> omega

def remaining (vs : List SSA.Value) (d : Demand) := missing d (positions vs)

private theorem unfilled (absent : a ≠ b) (sub : Within a b) : ∃ i, bit b i ∧ bit a i = false := by
  apply Classical.byContradiction
  intro none
  apply absent
  apply ext
  intro i _
  by_cases hit : bit a i
  · simp [hit,sub.at hit]
  · have no : bit b i = false := Bool.eq_false_iff.mpr (fun e => none ⟨i,e,Bool.eq_false_iff.mpr hit⟩)
    simp [hit,no]

private theorem added (mem : v ∈ vs) (ne : mask d v ≠ mask e v) (h : Grows d e) : remaining vs e < remaining vs d := by
  obtain ⟨i,set,unset⟩ := unfilled ne (h v)
  refine fewer h ?_ set unset
  exact List.mem_flatMap.mpr ⟨v,mem,List.mem_map.mpr ⟨i,List.mem_range.mpr (inside set),rfl⟩⟩

/-- A visit removes one outstanding item. Adding a pending visit
consumes at least one fresh bit from the finite domain. -/
def weight (vs : List SSA.Value) (d : Demand) := remaining vs d + d.pending.length

private theorem add (h : v ∈ vs) : weight vs (d.add v m) ≤ weight vs d := by
  rw [add_eq]
  split
  · rename_i hit
    have lt := added h (by rw [updated]; exact Ne.symm hit.2) (.enlarge d v m)
    have len : (enlarged d v m).pending.length ≤ d.pending.length + 1 := by
      unfold enlarged
      split <;> simp
    unfold weight
    omega
  · exact Nat.le_refl _

theorem spend (h : Inside vs rs) : weight vs (perform d rs) ≤ weight vs d := by
  induction rs generalizing d with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    exact Nat.le_trans (ih (fun _ m => h _ (.tail _ m))) (add (h r (.head _)))

private theorem dropped (ps : List (SSA.Value × Nat)) : missing {d with pending := tail} ps = missing d ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [missing,missing,ih]; rfl

def rank (c : Context) (d : Demand) := weight (domain c) d

theorem decreases (pending : d.pending = v :: tail) (s : Cache) :
    rank c (propagate c v {d with pending := tail} s).1 < rank c d := by
  rw [propagate_eq]
  have h := spend (d := {d with pending := tail}) (finite c v (mask d v) s)
  apply Nat.lt_of_le_of_lt h
  unfold rank weight remaining
  rw [dropped (d := d) (tail := tail),pending]
  simp

end

end ViveProofs.Optimization.BitDemand.Worklist
