-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Visits

/-! A complete lexical block preserves its binding structure and the
    values hidden by shadowing. This closes the abstract traversal
    proof for every lexical count body, including further loops. -/
namespace Vive.Compiler.Correspondence.Lexical
theorem Scope.Update.drop (h : Scope.Update seen s t) (n : Nat) :
    Scope.Update [] (s.drop n) (t.drop n) := by
  induction n generalizing s t seen with
  | zero => exact h.weaken (List.nil_subset _)
  | succ n ih =>
    cases h with
    | nil => exact .nil
    | cons _ r => exact ih r

namespace Count

private theorem route (h : Changed (frame name limit i s) y) :
    Sum.elim (Scope.Update [] s) (fun x => Changed s (clean x)) (direction y) := by
  rcases y with t|(l|r|v)
  · exact Scope.Update.drop h 3
  · exact Scope.Update.drop h 3
  · exact Scope.Update.drop h 3
  · exact True.intro

theorem Scan.restores (h : Scan n u body i s visits full tr out) (preserves : Preserves body) :
    Changed s (clean out) := by
  induction h with
  | done => exact Scope.Update.refl _ _
  | stop _ run end_ =>
    have kept := route (preserves run)
    rwa [end_] at kept
  | next _ run next_ _ ih =>
    have kept := route (preserves run)
    rw [next_] at kept
    exact ih.before kept

end Count

theorem Preserves.count (body : Preserves r) (rest : Preserves t) : Preserves (Count.run n bound r t) := by
  intro vars tr out run
  rcases (Count.run_iff body).mp run with ⟨_,rfl⟩|⟨u,_,_,_,_,_,y,_,scan,tail,_⟩
  · exact True.intro
  have kept := scan.restores body
  cases e : Count.clean y <;> rw [e] at kept tail
  · exact (rest tail).before kept
  · obtain ⟨_,rfl⟩ := tail; exact kept

/-- Each active exit has the same binding identities as the entry.
    Only the nearest visible binding of each name can change. -/
theorem Block.preserves (b : Block) : Preserves b.run := by
  induction b with
  | done => rintro _ _ _ ⟨_,rfl⟩; exact Scope.Update.refl _ _
  | declare _ _ _ _ ih => exact ih.declare
  | assign _ _ _ _ ih => exact Preserves.assign.after ih
  | branch _ _ _ _ _ a b c => exact Preserves.after (Preserves.select a b) c
  | loop _ _ _ _ a b => exact Preserves.after (Preserves.loop a) b
  | count _ _ _ _ _ a b => exact a.count b
  | transfer _ again =>
    rintro _ _ _ ⟨_,rfl⟩
    cases again <;> exact Scope.Update.refl _ _
  | ret _ _ =>
    intro _ _ _ h
    obtain ⟨_,_,rfl⟩ := (Computation.run_map _ _).mp h
    exact True.intro

/-- A range is evaluated at its original endpoint, followed by the
    sequential visits and the continuation in the enclosing scope.
    `Count.Scan.indices` and `Count.Scan.complete` identify the visits. -/
theorem Block.count_iff : (Block.count n d bound body rest).run vars trace out ↔
    ((bound.eval vars).Run trace none ∧ out = .inr (.answer none)) ∨
      ∃ u before during after_ xs full y, (bound.eval vars).Run before (some u) ∧
        Count.Scan n.text u body.run 0 vars xs full during y ∧
        Region.cases rest.run (.pure Sum.inr) (Count.clean y) after_ out ∧ trace = before ++ during ++ after_ :=
  Count.run_iff body.preserves

end Vive.Compiler.Correspondence.Lexical
