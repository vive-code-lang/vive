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

private theorem rejected (arms : Arms) (h : val.bind arms.select = none) :
    arms.route vars val = .inr (.answer none) := by
  cases val <;> simp_all [Arms.route]

/-- The scrutinee runs once. For a selected tag only the matching
    body runs, with its payload captured before any assignments.
    Return, break and continue all exit the pattern's lexical scope. -/
theorem Arms.run_iff {arms : Arms} {body : Fin arms.size → Action} : arms.run arg body vars log result ↔
    (∃ ws, (arg.value vars).Early log ws ∧ result = publishNow ws) ∨
    (∃ v, (arg.value vars).Run log v ∧ v.bind arms.select = none ∧ result = .inr (.answer none)) ∨
    ∃ ws, ∃ i : Fin arms.size, ∃ pre post out, (arg.value vars).Run pre (some ws) ∧ arms.select ws = some i ∧
      body i (arms[i].scope ws vars) post out ∧ result = Flow.remove arms[i].names.length out ∧ log = pre ++ post := by
  constructor
  · rintro ⟨_,_,_,start,finish_,rfl⟩
    rcases (Computation.run_handle _ _ _).mp start with ⟨v,trace,rfl⟩|⟨ws,e,rfl⟩
    · right
      by_cases no : v.bind arms.select = none
      · rw [rejected arms no] at finish_
        obtain ⟨rfl,rfl⟩ := finish_
        exact .inl ⟨v,by simpa using trace,no,rfl⟩
      cases v with
      | none => contradiction
      | some ws =>
        cases pick : arms.select ws with
        | none => simp [pick] at no
        | some i =>
          simp only [route,pick,Region.cases] at finish_
          obtain ⟨out,_,_,work,⟨rfl,rfl⟩,rfl⟩ := finish_
          exact .inr ⟨ws,i,_,_,out,trace,pick,work,rfl,by simp⟩
    · obtain ⟨rfl,rfl⟩ := finish_; exact .inl ⟨ws,by simpa using e,rfl⟩
  · rintro (⟨ws,er,rfl⟩|⟨v,src,miss,rfl⟩|⟨ws,i,pre,post,out,src,pick,work,rfl,rfl⟩)
    · exact ⟨publishNow ws,_,[],(Computation.run_handle _ _ _).mpr (.inr ⟨ws,er,rfl⟩),⟨rfl,rfl⟩,by simp⟩
    · exact ⟨.inr (.answer none),_,[],(Computation.run_handle _ _ _).mpr (.inl ⟨v,src,(rejected arms miss).symm⟩),⟨rfl,rfl⟩,by simp⟩
    · exact ⟨.inl (i,arms[i].scope ws vars),pre,post,(Computation.run_handle _ _ _).mpr (.inl ⟨some ws,src,by simp [route,pick]⟩),
        ⟨out,post,[],work,⟨rfl,rfl⟩,by simp⟩,rfl⟩

private theorem after_arm {arm : Arm} (h : Changed (arm.scope ws vars) out) :
    Changed vars (Flow.remove arm.names.length out) := by
  rcases out with xs|(xs|xs|v)
  all_goals try exact True.intro
  all_goals simpa [Changed,Flow.remove] using Scope.Update.drop h arm.names.length

theorem Preserves.discarded : Preserves (Computation.action (executeEffect e)) := by
  intro vars log out h
  rcases (Computation.run_handle _ _ _).mp h with ⟨x,_,rfl⟩|⟨_,_,rfl⟩
  · cases x <;> first | exact Scope.Update.refl _ _ | exact True.intro
  · exact True.intro

theorem Preserves.inspect {arms : Arms} {body : Fin arms.size → Action} (h : ∀ i, Preserves (body i)) :
    Preserves (arms.run arg body) := by
  intro vars log out run
  rcases Arms.run_iff.mp run with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,i,_,_,_,_,_,r,rfl,_⟩
  · exact True.intro
  · exact True.intro
  · exact after_arm (h i r)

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
  rcases (Count.run_iff body).mp run with ⟨_,_,rfl⟩|⟨_,rfl⟩|⟨u,_,_,_,_,_,y,_,scan,tail,_⟩
  · exact True.intro
  · exact True.intro
  have kept := scan.restores body
  cases e : Count.clean y <;> rw [e] at kept tail
  · exact (rest tail).before kept
  · obtain ⟨_,rfl⟩ := tail; exact kept

/-- Each active exit has the same binding identities as the entry.
    Only the nearest visible binding of each name can change. -/
theorem Block.preserves (b : Block) : Preserves b.run := by
  induction b with
  | labels => rintro _ _ _ ⟨_,_,_,_,⟨_,rfl⟩,_⟩; exact True.intro
  | done => rintro _ _ _ ⟨_,rfl⟩; exact Scope.Update.refl _ _
  | declare _ _ _ _ ih => exact ih.declare
  | assign _ _ _ _ ih => exact Preserves.assign.after ih
  | effect _ _ _ ih => exact Preserves.discarded.after ih
  | inspect _ _ _ _ _ a b => exact Preserves.after (Preserves.inspect a) b
  | branch _ _ _ _ _ a b c => exact Preserves.after (Preserves.select a b) c
  | loop _ _ _ _ a b => exact Preserves.after (Preserves.loop a) b
  | count _ _ _ _ _ a b => exact a.count b
  | transfer _ again =>
    rintro _ _ _ ⟨_,rfl⟩
    cases again <;> exact Scope.Update.refl _ _
  | ret _ _ =>
    intro _ _ _ h
    rcases (Computation.run_handle _ _ _).mp h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> exact True.intro

/-- A range is evaluated at its original endpoint, followed by the
    sequential visits and the continuation in the enclosing scope.
    `Count.Scan.indices` and `Count.Scan.complete` identify the visits. -/
theorem Block.count_iff : (Block.count n d bound body rest).run vars trace out ↔
    (∃ ws, (bound.eval vars).Early trace ws ∧ out = publishNow ws) ∨
    ((bound.eval vars).Run trace none ∧ out = .inr (.answer none)) ∨
      ∃ u before during after_ xs full y, (bound.eval vars).Run before (some u) ∧
        Count.Scan n.text u body.run 0 vars xs full during y ∧
        Region.cases rest.run (.pure Sum.inr) (Count.clean y) after_ out ∧ trace = before ++ during ++ after_ :=
  Count.run_iff body.preserves

end Vive.Compiler.Correspondence.Lexical
