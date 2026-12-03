-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler
import Vive.Analysis.Flow

/-! A bit of information per physical bank suffices to identify
an empty restore. An unsuccessful restore clears that bank's mark
on its distinct refusal edge. Cleanup can retain passed inputs. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference
abbrev Mask := List Nat

/-- A candidate set of workers and positions that may carry saved
words across method boundaries. Forks require a common clock. -/
structure Methods where
  signatures : List (String × Nat) := []
  mark : String → Mask := fun _ => []
  fixed : Bool := false

abbrev Methods.bound (m : Methods) (q : CheckedProc) := m.mark q.decl.name

def dirty (env : Methods) (q : CheckedProc) (old : Mask) (op : Instr) (dest : Nat) : Mask :=
  match op with
  | .step (.bank (.save k _)) .. => k :: old
  | .step (.bank (.restore _ k)) y _ => if dest = y then old else old.filter (· != k)
  | .step (.bank .cleanup) .. => old.filter (ValueInputs.retained q.decl)
  | .step (.call ..) .. => env.bound q ++ old
  | .step (.move s d) .. => s :: d :: old
  | _ => old

inductive Route (env : Methods) (q : CheckedProc) : Nat → Mask → Nat → Mask → Prop where
  | go (site : q.code[pc]? = some i) (edge : j ∈ i.successors) : Route env q pc old j (dirty env q old i j)

abbrev Visits (env : Methods) (q : CheckedProc) (pc : Nat) (full : Mask) := Analysis.Visit (Route env q) (env.bound q) pc full

theorem Visits.entry : Visits env q 0 (env.bound q) := Analysis.Visit.entry
theorem Visits.next (seen : Visits env q pc full) (site : q.code[pc]? = some i) (edge : j ∈ i.successors) :
    Visits env q j (dirty env q full i j) := Analysis.Visit.next seen (.go site edge)

def transfer (env : Methods) (q : CheckedProc) (pc : Nat) (full : Mask) :=
  match q.code[pc]? with
  | some i => i.successors.map (fun j => (j,dirty env q full i j))
  | none => []

def union (s t : Mask) := s ++ t.filter (!s.contains ·)
def solve (env : Methods) (q : CheckedProc) := Analysis.forward q.code.size (env.bound q) union (transfer env q)

abbrev Covers (full held : Mask) := ∀ i ∈ held, i ∈ full

private theorem union_covers (same : union old out == old) (prior : Covers out mask) : Covers old mask := by
  intro i hit
  have seen := prior i hit
  rw [←beq_iff_eq.mp same]
  by_cases known : i ∈ old <;> simp [union,seen,known]

private theorem filtered {keep : Nat → Bool} (h : Covers full held) : Covers (full.filter keep) (held.filter keep) := by
  intro i hit
  exact List.mem_filter.mpr ⟨h _ (List.mem_filter.mp hit).1,(List.mem_filter.mp hit).2⟩

private theorem after (h : Covers full held) : Covers (dirty env q full i j) (dirty env q held i j) := by
  unfold dirty
  split
  · intro idx member
    exact List.mem_cons.mpr ((List.mem_cons.mp member).imp_right (h idx))
  · split <;> first | exact h | exact filtered h
  · exact filtered h
  · intro i member
    exact List.mem_append.mpr ((List.mem_append.mp member).imp_right (h i))
  · intro i member
    simp only [List.mem_cons] at member ⊢
    exact member.imp_right (Or.imp_right (h i))
  · exact h

theorem Visits.facts (seen : Visits env q pc held) (ran : solve env q = some table) :
    ∃ full, (table[pc]?).join = some full ∧ Covers full held := by
  apply Analysis.facts_on_visit (meaning := Covers) ran (by intro _ h; exact h) union_covers _ seen
  intro _ full _ j _ h one
  cases one with
  | go site edge =>
    exact ⟨_,by simp only [transfer,site]; exact List.mem_map.mpr ⟨_,edge,rfl⟩,after h⟩

end Vive.Compiler.Optimization.Banks
