-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Propagation

namespace Vive.Core.Typing

private theorem cells_write (g : Env) (h : (Domain.arrays (Context.slots g)).le a b) (i : Nat) (x : SlotState) :
    (Domain.arrays (Context.slots g)).le (a.setIfInBounds i x) (b.setIfInBounds i x) := by
  obtain ⟨len,cmp⟩ := (Domain.arrays_iff _).mp h
  refine (Domain.arrays_iff _).mpr ⟨by simp [len],?_⟩
  intro j u v ha hb
  simp only [Array.getElem?_setIfInBounds,len] at ha hb
  split at ha
  · rename_i same
    simp [same] at ha hb
    rw [← ha.2,← hb.2]
    exact (Context.slots g j).refl _
  · rename_i ne
    simp [ne] at hb
    exact cmp _ _ _ ha hb

private theorem write_all (g : Env) (xs : List (Nat × SlotState)) (h : (Domain.arrays (Context.slots g)).le a b) :
    let write := fun (f : Frame) v => f.setIfInBounds v.1 v.2
    (Domain.arrays (Context.slots g)).le (xs.foldl write a) (xs.foldl write b) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons val xs ih => exact ih (cells_write g h val.1 val.2)

private theorem fact_weaker (h : y = none ∨ x = y) :
    (VacantSuffix.effect y ok op plan).join = none ∨
    (VacantSuffix.effect x ok op plan).join = (VacantSuffix.effect y ok op plan).join := by
  rcases h with rfl | rfl
  · unfold VacantSuffix.effect
    split
    · exact .inr rfl
    · exact .inl rfl
    · exact .inl rfl
  · exact .inr rfl

private theorem refuses_weaker (h : Context.Below g a b) (can : refuses g pc a op) : refuses g pc b op := by
  unfold refuses at *
  split <;> simp_all
  rcases h.2 with eq | eq <;> simp_all [VacantSuffix.put?]

private theorem advance_weaker (h : Context.Below g a b) (fixed : constantWrites g op) :
    Context.Below g (advance g a op ok) (advance g b op ok) := by
  refine ⟨?_,fact_weaker h.2⟩
  simp only [advance,unchanged_retire fixed,result,same_updates fixed (Context.width h)]
  exact write_all g _ h.1

private def regular (g : Env) : Instr → Bool
  | .step op .. => constantWrites g op
  | _ => true

private theorem weaker (edge : Next g pc a ins k s) (h : Context.Below g a b) (fix : regular g ins) :
    ∃ t, Next g pc b ins k t ∧ Context.Below g s t := by
  cases edge with
  | jump => exact ⟨_,.jump,h⟩
  | success => exact ⟨_,.success,advance_weaker h fix⟩
  | refusal can => exact ⟨_,.refusal (refuses_weaker h can),advance_weaker h fix⟩
  | preflight win => exact ⟨_,.preflight win,h⟩

namespace Flow

/-- Outside of returned window retirement and opening a partition, an
    instruction cannot read origins to decide which frame entries it writes. -/
def independent (g : Env) (code : Array Instr) := code.all (regular g)

/-- These constraints on a single table make no reference to derivation
    rounds, a worklist, or a search order. -/
def Solution (g : Env) (code : Array Instr) (t : Table) : Prop :=
  (tables g).le (start g code) t ∧ ClosedInto g code t t

private theorem Solution.includes {n : Notes} (h : Solution g code t) (table : n.frames[g.caller.name]? = some t)
    (edge : Includes g t (k,out)) : k < code.size ∧ Flows g n k out := by
  obtain ⟨len,all⟩ := (Domain.arrays_iff _).mp h.1
  obtain ⟨opt,hit,le⟩ := edge
  cases opt with
  | none => contradiction
  | some next =>
    have valid : k < (start g code).size := by rw [len]; exact (Array.getElem?_eq_some_iff.mp hit).1
    have bound : k < code.size := by simpa [start] using valid
    have w : next.frame.size = g.slots.size := by
      have cmp := all k _ _ (getElem?_pos (start g code) k valid) hit
      by_cases zero : k = 0
      · subst k
        simp [start,bound] at cmp
        exact (Context.width cmp).symm.trans (by simp [entry])
      have old : (start g code)[k]? = some none := by
        simp [start,Array.getElem?_setIfInBounds,Ne.symm zero,bound]
      exact all k _ _ old hit
    exact ⟨bound,next,by simp [Notes.point,table,hit],Context.fits le w⟩

/-- The solver itself establishes the edge conditions used by the explicit
    checker, independently of checks for operand legality or exit obligations. -/
theorem Solution.flows {n : Notes} (h : Solution g code t) (table : n.frames[g.caller.name]? = some t)
    (nonempty : 0 < code.size) :
    Flows g n 0 ⟨entry g,none⟩ ∧ ∀ pc s ins, n.point g.caller.name pc = some s → code[pc]? = some ins →
      ∀ k out, Next g pc s ins k out → k < code.size ∧ Flows g n k out := by
  constructor
  · have first : Includes g (start g code) (0,⟨entry g,none⟩) :=
      ⟨_,by simp [start,nonempty],(Context.optional g).refl _⟩
    exact (h.includes table (includes_weaken h.1 first)).2
  intro pc s ins point hit k out edge
  have exists_ : t[pc]? = some (some s) := by
    simp [Notes.point,table] at point
    cases atPC : t[pc]? <;> simp_all
  exact h.includes table (h.2 pc s ins exists_ hit k out edge)

def Principal (g : Env) (code : Array Instr) (t : Table) : Prop :=
  Solution g code t ∧ ∀ u, Solution g code u → (tables g).le t u

private theorem monotone (fixed : independent g code) (closed : ClosedInto g code a a)
    (le : (tables g).le b a) : ClosedInto g code b a := by
  intro pc s ins point fetch k t next
  obtain ⟨opt,hit,h⟩ := at_index le point
  cases opt with
  | none => contradiction
  | some v =>
    have ok := Array.all_eq_true'.mp fixed ins (Array.mem_of_getElem? fetch)
    obtain ⟨x,edge,weak⟩ := weaker next h ok
    obtain ⟨u,atU,broader⟩ := closed pc v ins hit fetch k x edge
    exact ⟨u,atU,(Context.optional g).trans (x := some t) (y := some x) weak broader⟩

private theorem below_solution (fixed : independent g code) (candidate : Solution g code t) :
    ∃ u, Inferred g code u ∧ (tables g).le u t :=
  within candidate.1 (fun _ le => monotone fixed candidate.2 le)

/-- The solver finds the least of *all* closed tables when the writes
    are independent of incoming origins. -/
theorem principal_iff (fixed : independent g code) : Inferred g code t ↔ Principal g code t := by
  constructor
  · intro h
    refine ⟨h.closed,fun u sol => ?_⟩
    obtain ⟨_,other,le⟩ := below_solution fixed sol
    rwa [← h.unique other] at le
  · rintro ⟨sol,least⟩
    obtain ⟨u,other,le⟩ := below_solution fixed sol
    rwa [← (tables g).antisymm le (least u other.closed)]

theorem solution_iff (fixed : independent g code) :
    (∃ t, Inferred g code t) ↔ ∃ u, Solution g code u :=
  ⟨fun ⟨t,h⟩ => ⟨t,h.closed⟩,fun ⟨_,h⟩ => (below_solution fixed h).imp fun _ q => q.1⟩

end Flow
end Vive.Core.Typing
