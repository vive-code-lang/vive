-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler
import Vive.Analysis.Flow

/-! A bit of information per physical bank suffices to identify
an empty restore. An unsuccessful restore clears that bank's mark
on its distinct refusal edge. Cleanup can retain passed inputs. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference
abbrev Mask := List Nat

def dirty (q : CheckedProc) (old : Mask) (op : Instr) (dest : Nat) : Mask :=
  match op with
  | .step (.bank (.save k _)) .. => k :: old
  | .step (.bank (.restore _ k)) y _ => if dest = y then old else old.filter (· != k)
  | .step (.bank .cleanup) .. => old.filter (ValueInputs.retained q.decl)
  | _ => old

inductive Route (q : CheckedProc) : Nat → Mask → Nat → Mask → Prop where
  | go (site : q.code[pc]? = some i) (edge : j ∈ i.successors) : Route q pc old j (dirty q old i j)

abbrev Visits (q : CheckedProc) (pc : Nat) (full : Mask) := Analysis.Visit (Route q) [] pc full

theorem Visits.entry : Visits q 0 [] := Analysis.Visit.entry
theorem Visits.next (seen : Visits q pc full) (site : q.code[pc]? = some i) (edge : j ∈ i.successors) :
    Visits q j (dirty q full i j) := Analysis.Visit.next seen (.go site edge)

def transfer (q : CheckedProc) (pc : Nat) (full : Mask) :=
  match q.code[pc]? with
  | some i => i.successors.map (fun j => (j,dirty q full i j))
  | none => []

def union (s t : Mask) := s ++ t.filter (!s.contains ·)
def solve (q : CheckedProc) := Analysis.forward q.code.size [] union (transfer q)

abbrev Covers (full held : Mask) := ∀ i ∈ held, i ∈ full

private theorem union_covers (same : union old out == old) (prior : Covers out mask) : Covers old mask := by
  intro i hit
  have seen := prior i hit
  rw [←beq_iff_eq.mp same]
  by_cases known : i ∈ old <;> simp [union,seen,known]

private theorem filtered {keep : Nat → Bool} (h : Covers full held) : Covers (full.filter keep) (held.filter keep) := by
  intro i hit
  exact List.mem_filter.mpr ⟨h _ (List.mem_filter.mp hit).1,(List.mem_filter.mp hit).2⟩

private theorem after (h : Covers full held) : Covers (dirty q full i j) (dirty q held i j) := by
  unfold dirty
  split
  · intro idx member
    exact List.mem_cons.mpr ((List.mem_cons.mp member).imp_right (h idx))
  · split <;> first | exact h | exact filtered h
  · exact filtered h
  · exact h

theorem Visits.facts (seen : Visits q pc held) (ran : solve q = some table) :
    ∃ full, (table[pc]?).join = some full ∧ Covers full held := by
  apply Analysis.facts_on_visit (meaning := Covers) ran (by intro _ h; exact h) union_covers _ seen
  intro _ full _ j _ h one
  cases one with
  | go site edge =>
    exact ⟨_,by simp only [transfer,site]; exact List.mem_map.mpr ⟨_,edge,rfl⟩,after h⟩

end Vive.Compiler.Optimization.Banks
