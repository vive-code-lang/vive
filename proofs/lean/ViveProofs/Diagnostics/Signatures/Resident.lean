-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Inventory
import Vive.Core.ExclusiveSlices.Parameters
import Vive.Core.SourceScope.Visibility

/-! Resident edit adapters consist of bounds checks, transfers, calls and returns. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ExclusiveSlices

private def Rows (d : Proc) (xs : Array Line) : Prop :=
  (xs.toList.all fun row => multiple row.words) ∧
  xs.toList.map Line.location = List.replicate xs.size d.location

private theorem Rows.append (a : Rows d xs) (b : Rows d ys) : Rows d (xs ++ ys) := by
  simp [Rows, a.1, a.2, b.1, b.2, List.replicate_append_replicate]

private theorem Rows.drops (test : Slot → Bool) (args : List Slot) :
    Rows d (args.filterMap fun s => if test s then
      some ({location := d.location, content := .text ["drop",s.name]} : Line) else none).toArray := by
  simp [Rows, List.all_eq_true, List.eq_replicate_iff, List.mem_filterMap]
  constructor
  · intro x _
    cases test x <;> rfl
  · rintro _ _ _ _ _ rfl rfl
    rfl

private theorem Rows.push (h : Rows d rows) (a : Rows d #[line]) : Rows d (rows.push line) := by
  rw [Array.push_eq_append_singleton]
  exact h.append a

private theorem Rows.maybe (c : Bool) (r : Rows d xs) : Rows d (if c then #[] else xs) := by
  split <;> first | exact r | exact ⟨rfl,rfl⟩

private theorem Rows.close (c : Bool) {a a' : String} {b b' : List (String × Nat)}
    (r : Rows d xs) (s : Rows d ys) :
    Rows d (if c then (a,b,xs) else (a',b',ys ++ xs)).2.2 := by
  split <;> first | exact r | exact s.append r

private theorem attached {q d : Proc} (site : q.location = d.location) (rows : Rows d q.body) :
    Attached d q := .fixed site rows.1 (by unfold flat; rw [site]; exact rows.2)

private theorem worker (ok : editWorker n spelling sym d kind = .ok pair) : Attached d pair.1 := by
  simp only [editWorker,pure_bind] at ok
  split at ok <;> try contradiction
  rcases selected ok with ok | ok <;> try contradiction
  rcases selected ok with ok | ok <;> try contradiction
  cases kind <;> cases Except.ok.inj ok <;> refine attached ?_ ?_ <;> try rfl
  all_goals
    change Rows d ((_ ++ _) : Array Line)
    apply Rows.append
    · first
      | apply Rows.append
        · first | exact ⟨rfl,rfl⟩ | apply Rows.append <;> exact ⟨rfl,rfl⟩
        · first | exact ⟨rfl,rfl⟩ | apply Rows.maybe; exact ⟨rfl,rfl⟩
      | exact ⟨rfl,rfl⟩
    · try apply Rows.close
      all_goals first | exact ⟨rfl,rfl⟩ | exact (Rows.drops _ _).push ⟨rfl,rfl⟩

def Resident (scope : ProcedureScope) (q : Proc) :=
  ∃ origin name d, scope.resolve origin name = .ok d ∧ Attached d q

theorem editors (ok : editTargets records scope n stem procs = .ok (targets,edits_)) :
    ∀ w ∈ edits_, Resident scope w.1 := by
  intro entry mem
  obtain ⟨_,_,_,_,_,resolve,made⟩ := editTargets_produced ok entry mem
  obtain ⟨_,resolve⟩ := ProcedureScope.resolveCall_origin resolve
  exact ⟨_,_,_,resolve,worker made⟩

theorem edits (ok : editTargets records scope n stem procs = .ok (targets,edits_)) :
    (edits_.map Prod.fst).all wide := by
  rw [List.all_eq_true]
  intro q member
  obtain ⟨pair,hit,rfl⟩ := List.mem_map.mp member
  obtain ⟨_,_,_,_,site⟩ := editors ok _ hit
  exact site.wide

end ViveProofs.Diagnostics.Signatures
