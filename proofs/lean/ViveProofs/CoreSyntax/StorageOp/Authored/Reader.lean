-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Declare
import ViveProofs.CoreSyntax.StorageOp.Authored.Line

/-! Scope and label visibility for a complete physical body.
    Each state carries both the running local declarations
    and the locals of its expanded code. -/
namespace ViveProofs.CoreSyntax.StorageOp.Authored
open Vive.Core
open Vive.Frontend.Body
open Result (bind_ok)

def Labels (p : Proc) := ∀ addr ∈ p.labels, Visible addr.1

theorem internal (h : Body.Internal n.toList) : Visible n := by
  rintro ⟨_,_,source,found⟩
  exact (Body.sentence_unwritten source _ found h).elim

private theorem advance (ok : Labels p) (prog : Body.Progress p seen label q next) : Labels q := by
  obtain ⟨_,labels,fresh⟩ := prog.emitted.labels
  intro addr m
  rw [labels,List.mem_append] at m
  rcases m with m | m
  · exact internal (fresh _ m).1
  · cases label with
    | none => exact ok _ m
    | some k =>
      rcases List.mem_cons.mp m with rfl | m
      · exact fun _ => (prog.valid k rfl).1
      · exact ok _ m

private def LocalState (r : Reader) := Locals r.proc ∧ SlotNames r.locals.toList

private theorem appended (scope : TypeScope) (okay : LocalState r)
    (h : step scope.resolve records fields r ln = .ok next) : LocalState next := by
  unfold step at h
  simp only [pure_bind,bind_pure] at h
  split at h
  case' isTrue =>
    split at h
    case h_1 =>
      obtain ⟨e,slots⟩ := declared scope okay.2 h
      exact ⟨e.symm ▸ okay.1,slots⟩
    have initial : Locals {r.proc with locals := r.locals.toList} := okay.2
  case' isFalse => have initial := okay.1
  all_goals
    obtain ⟨⟨q,labels⟩,append,final⟩ := bind_ok h
    cases final
    refine ⟨?_,okay.2⟩
    have cmd := Linked.problem_iff.mp append
    split at cmd
    · exact line initial cmd
    · obtain ⟨_,_,cmd⟩ := bind_ok cmd
      exact line initial cmd

private theorem scanned (scope : TypeScope) (slots : LocalState r) (labels : Labels r.proc)
    (h : Body.scan scope.resolve records fields r rows = .ok next) : LocalState next ∧ Labels next.proc := by
  induction rows generalizing r with
  | nil => cases h; exact ⟨slots,labels⟩
  | cons _ _ ih =>
    rw [Body.scan,List.foldlM_cons] at h
    obtain ⟨_,first,rest⟩ := bind_ok h
    exact ih (appended scope slots first) (advance labels (Body.step_progress first)) rest

theorem body (scope : TypeScope) (names : Locals p) (labels : Labels p)
    (h : read scope.resolve records fields loc p rows = .ok q) : Locals q ∧ Labels q := by
  obtain ⟨_,run,_,_,rfl⟩ := Body.read_parts.mp h
  have initial : LocalState (start p) := ⟨names,by simpa [start,Locals] using names⟩
  obtain ⟨last,visible⟩ := scanned scope initial labels run
  exact ⟨last.1,fun x m => visible x (List.mem_reverse.mp m)⟩

end ViveProofs.CoreSyntax.StorageOp.Authored
