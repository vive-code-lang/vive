-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SliceIssues.Stages

/-! The first rejected group identifies its signature or its first invalid source instruction. -/
namespace ViveProofs.Diagnostics.SliceIssues
open Vive.Core

open ExclusiveSlices

def lowerAt (records : List Record) (scope : ProcedureScope) (ids : List (String × String)) (edits : EditTargets)
    (n : Names) (d : Proc) (spans : List Child) (line : Line) :=
  Check.atSource line.location (lowerLine records scope ids edits n d spans line)

abbrev RowProblem records scope ids edits n (d : Proc) spans :=
  FirstError (lowerAt records scope ids edits n d spans) d.body.toList

theorem RowProblem.causeOf {d : Proc} (h : RowProblem records scope ids edits n d spans i msg) :
    ∃ line why, d.body[i]? = some line ∧ lowerLine records scope ids edits n d spans line = .error why ∧
      msg = report line.location why := by
  obtain ⟨line,hit,bad⟩ := h.item
  obtain ⟨cause,why,fmt⟩ := (atSource_iff _).mp bad
  exact ⟨line,cause,by simpa using hit,why,fmt⟩

def Header (d : Proc) (msg : String) := ∃ why, msg = report d.location why
def Refusal records scope ids edits n (d : Proc) (msg : String) :=
  Header d msg ∨ ∃ spans i, RowProblem records scope ids edits n d spans i msg

private theorem row (bad : d.body.mapM (lowerAt records scope ids edits n d spans) = .error msg) :
    Refusal records scope ids edits n d msg := by
  right
  refine ⟨spans,?_⟩
  exact (orderedMap_error_iff ..).mp ((orderedMap_eq ..).trans bad)

private theorem header (bad : Check.atSource d.location r = .error msg) : Header d msg := by
  obtain ⟨why,_,err⟩ := (atSource_iff _).mp bad
  exact ⟨why,err⟩

private theorem condition {cond : Prop} [Decidable cond] {yes no : Result α}
    (bad : (if cond then yes else no) = .error msg) : yes = .error msg ∨ no = .error msg := by
  split at bad <;> simp [bad]

private theorem guarded {f : Slot → Unit → Result (ForInStep Unit)} {cs : List Slot}
    (run : forIn cs start f = .error msg) (one : ∀ c s e, f c s = .error e → Header d e) : Header d msg := by
  induction cs generalizing start with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.forIn_cons] at run
    rcases (bind_error _ _).mp run with bad | ⟨step,_,err⟩
    · exact one _ _ _ bad
    cases step <;> first | contradiction | exact ih err

theorem group (bad : lowerProc records scope ids edits n pairs bound d = .error msg) : Refusal records scope ids edits n d msg := by
  simp only [lowerProc,pure_bind] at bad
  rcases condition bad with bad | bad
  · cases bad; left; exact ⟨"exclusive children must be leading borrowed parameters",rfl⟩
  rcases (bind_error _ _).mp bad with bad | ⟨_,_,bad⟩
  · left
    apply guarded bad
    intro c _ e h
    split at h <;> try contradiction
    cases h
    exact ⟨_,rfl⟩
  rcases condition bad with bad | bad
  · rcases (bind_error _ _).mp bad with bad | ⟨_,_,bad⟩
    · exact row bad
    · contradiction
  rcases condition bad with bad | bad
  · cases bad; left; exact ⟨"an exclusive child requires a checked callee",rfl⟩
  split at bad
  case h_2 => cases bad; left; exact ⟨"expected an exclusive child",rfl⟩
  rcases (bind_error _ _).mp bad with bad | ⟨spans,_,bad⟩
  · left
    split at bad <;> try contradiction
    · split at bad <;> try contradiction
      cases bad; exact ⟨"the children of one split must have the same element type",rfl⟩
    · cases bad; exact ⟨"a scoped callee takes one child or one pair of children",rfl⟩
  rcases (bind_error _ _).mp bad with bad | ⟨_,_,bad⟩
  · exact .inl (header bad)
  split at bad
  case h_2 => cases bad; left; exact ⟨"missing scoped callee",rfl⟩
  rcases (bind_error _ _).mp bad with bad | ⟨_,_,bad⟩
  · exact row bad
  rcases (bind_error _ _).mp bad with bad | ⟨_,_,bad⟩
  · split at bad <;> try contradiction
    exact .inl (header bad)
  rcases (bind_error _ _).mp bad with bad | ⟨_,_,bad⟩
  · obtain ⟨i,issue⟩ := (list_error_iff ..).mp bad
    obtain ⟨c,_,err⟩ := issue.item
    left
    split at err
    · split at err <;> try contradiction
      cases err; exact ⟨"missing child count",rfl⟩
    · cases err; exact ⟨"missing child start",rfl⟩
  repeat' first | contradiction | split at bad

end ViveProofs.Diagnostics.SliceIssues
