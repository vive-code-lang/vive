-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Elaborate
import ViveProofs.Parser.Operations.Source

/-! The production role elaborator accepts only qualified root calls and
    nonempty continuations ending in exactly one terminal action. These
    are the remaining syntactic premises for a retained operation. -/
namespace ViveProofs.Parser.Operations
open Vive.Surface (Token)
open Vive.Surface.Operations (Action elaborate)
open Vive.Surface.Operations.Plan

private def Succeeds (c : Context) (p : M α) := ∃ s : Build, ∃ (x : α) (t : Build), p.run c s = .ok (x,t)

private theorem Succeeds.bind (h : Succeeds c (p >>= k)) : Succeeds c p ∧ ∃ a, Succeeds c (k a) := by
  obtain ⟨s,x,t,ok⟩ := h
  change Except.bind (p.run c s) (fun (a,u) => (k a).run c u) = .ok (x,t) at ok
  cases hit : p.run c s with
  | error e => rw [hit] at ok; cases ok
  | ok v =>
    obtain ⟨a,u⟩ := v
    rw [hit] at ok
    exact ⟨⟨s,a,u,hit⟩,a,u,x,t,ok⟩

private theorem Succeeds.follow (h : Succeeds c (p >>= fun _ => q)) : Succeeds c q := h.bind.2.choose_spec

private theorem Succeeds.read (k : Context → M α) : Succeeds c (read >>= k) ↔ Succeeds c (k c) := Iff.rfl

private theorem problem_failed (h : Succeeds c (problem (α := α) tok part why)) : False := by
  obtain ⟨s,x,t,ok⟩ := h
  cases ok

private theorem operation_valid (h : Succeeds c (operation tok)) : Callee tok := by
  unfold operation at h
  rw [Succeeds.read] at h
  split at h
  · exact .inl ⟨_,by assumption⟩
  · exact .inr ⟨_,by assumption⟩
  · exact (problem_failed h.bind.1).elim

private theorem call_valid (h : Succeeds c (prepareCall tok args both live path)) : Callee tok := by
  unfold prepareCall at h
  exact operation_valid h.bind.1

private theorem end_valid (h : Succeeds c (endOfBody rest)) : rest = [] := by
  cases rest with
  | nil => rfl
  | cons a as =>
    unfold endOfBody at h
    simp only [Succeeds.read] at h
    exact (problem_failed h).elim

private theorem array_actions (ts : Array Action) : sizeOf ts = 1 + sizeOf ts.toList := by cases ts; simp

private theorem sequence_valid (h : Succeeds c (sequence acts live edge path j prev)) : ValidBody acts := by
  rw [sequence,Succeeds.read] at h
  cases acts with
  | nil => exact (problem_failed h).elim
  | cons act rest =>
    cases act with
    | localWord => exact .before (by intro eq; cases eq) .local_ (sequence_valid h.follow)
    | drop => exact .before (by intro eq; cases eq) .drop (sequence_valid h.follow)
    | exchange => exact .before (by intro eq; cases eq) .exchange (sequence_valid h.follow)
    | finish =>
      obtain rfl := end_valid h.follow
      exact .last rfl .finish
    | forward tok args =>
      obtain ⟨target,⟨yes,no,ok,err⟩,tail⟩ := h.bind
      obtain rfl := end_valid tail.follow.follow.follow.follow
      exact .last rfl (.forward (call_valid target))
    | call tok args good bad both =>
      obtain ⟨target,⟨yes,no,ok,err⟩,tail⟩ := h.bind
      have success := sequence_valid tail.follow.bind.1
      have other := tail.follow.follow
      cases bad with
      | none =>
        obtain rfl := end_valid other
        exact .last rfl (.call (call_valid target) success (by simp))
      | some actions =>
        have refusal := sequence_valid other.follow.bind.1
        obtain rfl := end_valid other.follow.follow
        exact .last rfl (.call (call_valid target) success (by simpa))
termination_by sizeOf acts
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals (try simp only [array_actions]) <;> omega

private theorem branch_valid (h : Succeeds c (branch edge label live acts)) : ValidArm acts := by
  rintro xs rfl
  unfold branch at h
  rw [Succeeds.read] at h
  exact sequence_valid h.follow.follow

private theorem bodies_valid (h : Succeeds c (bodies entry)) : ValidArm c.parsed.ok ∧ ValidArm c.parsed.err := by
  unfold bodies at h
  rw [Succeeds.read] at h
  obtain ⟨_,⟨yes,no⟩,more⟩ := h.follow.bind
  obtain ⟨_,⟨good,bad⟩,arms⟩ := more.follow.bind
  exact ⟨branch_valid arms.bind.1,branch_valid arms.follow⟩

theorem ok_bind {m : Except String α} {k : α → Except String β}
    (h : (m >>= k) = .ok x) : ∃ a, m = .ok a ∧ k a = .ok x := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a,rfl,h⟩

private theorem context_valid (h : selectProvider path op resolve reserved = .ok c) :
    c.parsed = op ∧ Provider op.target := by
  unfold selectProvider at h
  split at h
  · have target : Provider op.target := ⟨_,by assumption⟩
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨_,_,h⟩ := ok_bind h
      obtain ⟨_,_,h⟩ := ok_bind h
      split at h
      · cases h
      · cases h; exact ⟨rfl,target⟩
  · cases h

theorem elaborate_valid (h : elaborate path op resolve reserved = .ok unit) : ValidDeclaration op := by
  unfold elaborate at h
  obtain ⟨c,made,h⟩ := ok_bind h
  obtain ⟨⟨frame,entry⟩,_,h⟩ := ok_bind h
  obtain ⟨⟨x,t⟩,sent,_⟩ := ok_bind h
  obtain ⟨rfl,target⟩ := context_valid made
  obtain ⟨yes,no⟩ := bodies_valid ⟨_,x,t,sent⟩
  exact ⟨target,yes,no⟩

/-- Every accepted operation body has an S0 derivation on the whole token slice. -/
theorem checked_derives (parse : Vive.Surface.Operations.parse path ts = .ok op)
    (lower : elaborate path op resolve reserved = .ok unit)
    (rules : Grammar.Supplies g operationShapes) (safe : Declarations.excludesSentinel g)
    (clean : ∀ tok ∈ ts.toList, tok.text ≠ "<eof>") :
    Grammar.Derives g Grammar.Lexical.vocabulary (.ref "declaration") ts.toList :=
  (parse_iff.mp parse).derives (elaborate_valid lower) rules safe clean

end ViveProofs.Parser.Operations
