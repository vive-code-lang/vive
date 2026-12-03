-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Sites
import ViveProofs.Cost.Typing

/-! A closer bound for the typed solver. An exact non-loan slot
    cannot change under a join. A forgettable non-loan slot may lose
    definite occupancy once. Only loan slots can widen their parent
    sets. These costs are charged independently for each PC. -/
namespace ViveProofs.Cost.Typing

open Vive.Core Vive.Core.Typing
open Vive.Analysis (Domain)
open Worklist (weight)

/-- An upper bound on strict changes to one reached slot. -/
def slotHeight (n : Nat) (slot : Slot) :=
  if slot.ty.isLoan then n + 2 else if forgettable slot then 1 else 0

/-- One activation, one vacancy fact, and the possible changes in
    each slot. In an all-scalar frame `precision slots ≤ slots.length+2`. -/
def precision (slots : List Slot) := weight (slotHeight slots.length) slots + 2

def budgetFor (n : Nat) (slots : List Slot) := max 1 (n * precision slots)

theorem precision_le (slots : List Slot) : precision slots ≤ height slots.length := by
  have cap : ∀ s ∈ slots, slotHeight slots.length s ≤ slots.length + 2 := by
    intros
    unfold slotHeight
    split <;> (try split) <;> omega
  exact Nat.add_le_add_right (Worklist.weight_le _ slots cap) 2

theorem no_loans (nonloan : ∀ s ∈ slots, s.ty.isLoan = false) : precision slots ≤ slots.length + 2 := by
  have cap : ∀ s ∈ slots, slotHeight slots.length s ≤ 1 := by
    intro s hs
    simp only [slotHeight,nonloan s hs,Bool.false_eq_true,if_false]
    split <;> omega
  simpa [precision] using Nat.add_le_add_right (Worklist.weight_le _ slots cap) 2

private def slotRank (slot : Slot) (n : Nat) (s : SlotState) :=
  if slot.ty.isLoan then (States.domain slot n).rank s
  else if forgettable slot && s != .maybeScalar then 1 else 0

private theorem slot_le (slot : Slot) (n : Nat) (s : SlotState) :
    slotRank slot n s ≤ slotHeight n slot := by
  by_cases loan : slot.ty.isLoan
  · simpa [slotRank,slotHeight,loan] using States.bound slot n s
  by_cases free : forgettable slot <;> simp [slotRank,slotHeight,loan,free]
  split <;> omega

private def ranked (slot : Slot) (n : Nat) : Domain SlotState :=
  { (States.domain slot n) with
    rank := slotRank slot n
    growth := by
      intro x y h
      by_cases loan : slot.ty.isLoan
      · simpa [slotRank,loan] using (States.domain slot n).growth h
      rcases h with same | ⟨free,rfl,_⟩ | ⟨_,read,_⟩
      · exact .inl same
      · by_cases same : x = .maybeScalar
        · exact .inl same
        right
        simp [slotRank,loan,free,same]
      · exact (loan read).elim }

private def slots (g : Env) (i : Nat) := ranked (g.slot i) g.slots.size

private theorem frame_le (g : Env) (i : Nat) (xs : List SlotState) :
    Domain.weight (slots g) i xs ≤
      weight (fun j => slotHeight g.slots.size (g.slot j)) (List.range' i xs.length) := by
  induction xs generalizing i with
  | nil => simp [Domain.weight]
  | cons x xs ih =>
    simp only [Domain.weight,List.length_cons,List.range'_succ,Worklist.weight_cons]
    exact Nat.add_le_add (slot_le (g.slot i) _ x) (ih (i+1))

private theorem ordered (g : Env) : (List.range g.slots.size).map g.slot = g.slots.toList := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.length_map,List.length_range] at hi
  simp [Env.slot,hi]

private def score (g : Env) (x : Point) :=
  (Domain.arrays (slots g)).rank x.frame + x.vacancy.toList.length

private theorem score_lt {g : Env} {x : Point} (size : x.frame.size = g.slots.size) :
    score g x < precision g.slots.toList := by
  have le := frame_le g 0 x.frame.toList
  simp only [Array.length_toList, size, ← List.range_eq_range'] at le
  have same : weight (fun j => slotHeight g.slots.size (g.slot j)) (List.range g.slots.size) =
      weight (slotHeight g.slots.size) g.slots.toList := by
    conv => rhs; rw [← ordered g]
    simp [weight,List.map_map,Function.comp_def]
  rw [same] at le
  simp only [score,Domain.arrays,precision,Array.length_toList]
  cases x.vacancy <;> simp <;> omega

private theorem score_falls (h : Context.Below g a b) : a = b ∨ score g b < score g a := by
  have le : (Domain.arrays (slots g)).le a.frame b.frame := by
    apply (Domain.arrays_iff _).mpr
    exact (Domain.arrays_iff (Context.slots g)).mp h.1
  have frames := (Domain.arrays _).growth le
  rcases a with ⟨f,x⟩
  rcases b with ⟨f',y⟩
  have vacancy := h.2
  dsimp only at frames vacancy
  rcases frames with rfl | smaller <;> cases x <;> cases y <;> simp_all [score]; omega

private def rank (g : Env) : Option Point → Nat
  | none => precision g.slots.toList
  | some a => score g a

private theorem falling (g : Env) : Propagation.Falls (Flow.rules g).domain (rank g) := by
  intro x y le diff
  cases x <;> cases y
  · contradiction
  · exact score_lt le
  · contradiction
  · exact (score_falls le).resolve_left (fun eq => diff (congrArg some eq))

/-- Count the possible outcomes before learning vacancy facts at
    individual sites. Both refusals of a windowed call are charged. -/
def arityAt (g : Env) (code : Array Instr) (pc : Nat) :=
  match code[pc]? with
  | some (.jump _) => 1
  | some (.step op ..) => 1 + (if g.caller.mayRefuse g.withoutErr pc op then 1 else 0) +
      (if preflight op then 1 else 0)
  | _ => 0

def edgeCount (g : Env) (code : Array Instr) := weight (arityAt g code) (List.range code.size)

private theorem local_edges (g : Env) (a : Flow.Table) (code : Array Instr) (pc : Nat) :
    (Vive.Analysis.Propagation.issue (Flow.rules g) code a pc).length ≤ arityAt g code pc := by
  unfold Vive.Analysis.Propagation.issue
  split
  · rename_i x ins _ hit
    unfold arityAt
    rw [hit]
    cases ins with
    | fault | ret _ => exact Nat.zero_le _
    | jump _ => exact Nat.le_refl _
    | step op y n =>
      change (((y,advance g x op true) ::
        (if refuses g pc x op then [(n,advance g x op false)] else [])) ++
        (if preflight op then [(n,x)] else [])).length ≤ _
      by_cases refused : g.caller.mayRefuse g.withoutErr pc op <;>
        by_cases pre : preflight op <;> simp [refuses,refused,pre] <;> split <;> simp
  · exact Nat.zero_le _

variable {g : Env} {code : Array Instr}

/-- Each instruction is queried at most once per unit of local precision.
    The count includes duplicates within a batch and revisits in later batches. -/
theorem per_site (run : Propagation.Trace (Flow.rules g) code (Propagation.first (Flow.rules g) code) ws out)
    (valid : pc < code.size) :
    (Propagation.visits ws).count pc ≤ precision g.slots.toList := by
  simpa [valid,rank] using run.count (falling g) (initial g) pc

/-- The cost of visiting sites is at most the number of instructions
    times their precision. With no instructions there is one empty query.
    Each table keeps one cell per instruction. -/
theorem refined (run : Propagation.Trace (Flow.rules g) code (Propagation.first (Flow.rules g) code) ws out) :
    Propagation.Bounded (Flow.rules g) code ws (budgetFor code.size g.slots.toList) 3 := by
  have bound : Propagation.sites ws ≤ budgetFor code.size g.slots.toList :=
    run.total (falling g) (initial g)
  refine ⟨run.rounds_le (by simp [Propagation.first]),bound,?_,?_⟩
  · exact Nat.le_trans (Propagation.generated_le (arity g) ws) (Nat.mul_le_mul_right 3 bound)
  intro w hw
  have size := ((Domain.arrays_iff _).mp (run.includes w hw)).1.symm
  simpa [Propagation.first,Vive.Analysis.Propagation.start] using size

/-- Over all rounds the number of demands is at most the number
    of possible outcomes in the graph times the per-site precision. -/
theorem edges (run : Propagation.Trace (Flow.rules g) code (Propagation.first (Flow.rules g) code) ws out) :
    Propagation.generated (Flow.rules g) code ws ≤ precision g.slots.toList * edgeCount g code := by
  apply run.edges (falling g) (initial g) (price := arityAt g code)
    (fun a pc => local_edges g a code pc)
  intro empty
  simp [arityAt,Array.getElem?_eq_none (by omega : code.size ≤ 0)]

end ViveProofs.Cost.Typing
