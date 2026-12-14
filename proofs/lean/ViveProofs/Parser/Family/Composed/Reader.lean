-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Run

/-! The mutually recursive production readers yield precisely
    the ordered trace. The source interval and the remaining tuples
    give a well-founded induction even at arbitrary nesting depth. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer catalogEnd)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Core.Result (bind_ok)
open Output (Flow)

private theorem explain (task : Task) (h : walk r task s = .ok t) :
    ∃ rows, Walk r task s t rows := by
  cases which : task with
  | copies b env tuples =>
    rw [which] at h
    cases values : tuples with
    | nil =>
      rw [values] at h
      cases h; exact ⟨[],.empty⟩
    | cons v vs =>
      rw [values,cons_eq] at h
      obtain ⟨p,one,remaining⟩ := bind_ok h
      obtain ⟨_,head⟩ := explain _ one
      obtain ⟨_,tail⟩ := explain _ remaining
      exact ⟨_,.copy head tail⟩
  | group body env =>
    rw [which,group_eq] at h
    obtain ⟨_,one,eq⟩ := bind_ok h
    obtain ⟨_,step⟩ := explain _ one
    cases eq
    exact ⟨_,.marked step⟩
  | rows body env i prev =>
    rw [which] at h
    by_cases live : i < body.rows.size
    · rw [step_eq live] at h
      obtain ⟨book,entered,act⟩ := bind_ok h
      obtain ⟨step,read,more⟩ := bind_ok act
      have chosen := (action_iff live).mp read
      cases step with
      | none =>
        cases site : Vive.Surface.Frame.FamilyAssembly.leafEnd? body.rows i (Vive.Surface.Frame.FamilyOutput.directive body r.writer.mask i) <;>
          simp only [site] at more
        · split at more
          next yes =>
            have advance : i+1 ≤ catalogEnd body i := (FamilyBody.seek_bounds ..).1
            obtain ⟨xs,made,remaining⟩ := bind_ok more
            obtain ⟨_,tail⟩ := explain _ remaining
            exact ⟨_,.project live entered chosen site yes made tail⟩
          next ordinary =>
            have advance := step_gt (mask:=r.writer.mask) live
            obtain ⟨p,one,remaining⟩ := bind_ok more
            obtain ⟨_,part,left⟩ := r.emit.mp one
            obtain ⟨_,tail⟩ := explain _ remaining
            exact ⟨_,.emit live entered chosen site ordinary part left tail⟩
        · have bounds := Staged.leaf_span live site
          obtain ⟨xs,rendered,remaining⟩ := bind_ok more
          obtain ⟨_,tail⟩ := explain _ remaining
          exact ⟨_,.assembly live entered chosen site (Staged.render_iff.mp rendered) tail⟩
      | some pair =>
        obtain ⟨stop,op⟩ := pair
        cases op with
        | binding name value =>
          have advance := chosen.progress live
          obtain ⟨_,tail⟩ := explain _ more
          exact ⟨_,.local_ live entered chosen tail⟩
        | rows f test =>
          obtain ⟨sub,read,more⟩ := bind_ok more
          have child := nested_iff.mp read
          have bounds := child.smaller (chosen.progress live)
          obtain ⟨_,allowed,more⟩ := bind_ok more
          obtain ⟨_,begin_,more⟩ := bind_ok more
          obtain ⟨_,opening,pre⟩ := begin_iff.mp begin_
          obtain ⟨p,one,remaining⟩ := bind_ok more
          obtain ⟨_,part⟩ := explain _ one
          obtain ⟨_,tail⟩ := explain _ remaining
          exact ⟨_,.nest live entered chosen child (r.check.mp allowed) opening pre part tail⟩
    · have done := Nat.le_of_not_gt live
      rw [end_eq done] at h
      cases h; exact ⟨[],.end_ done⟩
termination_by task.measure
decreasing_by
  all_goals subst task
  all_goals try subst tuples
  all_goals simp_wf
  all_goals simp only [Task.measure,all,List.length_cons,Nat.sub_zero]
  all_goals first | (apply Prod.Lex.right; omega) | (apply Prod.Lex.left; omega)

theorem walk_iff : walk r task s = .ok t ↔ ∃ rows, Walk r task s t rows :=
  ⟨explain _,fun ⟨_,h⟩ => h.executes.1⟩

/-- An invocation appends the rows it derived to the enclosing output. -/
def perform (r : Rules) (task : Task) (s : Buffer) : Except String Buffer := do
  let final ← walk r task (.start r.writer.codes)
  return s ++ final.rows

theorem perform_iff : perform r task s = .ok t ↔
    ∃ rows, Trace r task rows ∧ Flow s rows t := by
  constructor
  · intro h
    obtain ⟨out,done,eq⟩ := bind_ok h
    obtain ⟨xs,derivation⟩ := walk_iff.mp done
    cases eq
    have same : out.rows.toList = xs := derivation.executes.2
    exact ⟨_,⟨_,derivation⟩,same ▸ Array.toList_append⟩
  · rintro ⟨xs,⟨out,derivation⟩,flow⟩
    obtain ⟨done,same⟩ := derivation.executes
    have adds : Flow s xs (s ++ out.rows) := (show out.rows.toList = xs from same) ▸ Array.toList_append
    rw [perform,done,←adds.unique flow]
    rfl

theorem Trace.executes (h : Trace r task rows) (s : Buffer) :
    ∃ t, perform r task s = .ok t ∧ Flow s rows t := by
  have appended : Flow s rows (rows.foldl Array.push s) := Output.flow_iff.mp rfl
  exact ⟨_,perform_iff.mpr ⟨_,h,appended⟩,appended⟩

theorem Trace.unique (h : Trace r task xs) (k : Trace r task ys) : xs = ys := by
  obtain ⟨_,left⟩ := h
  obtain ⟨_,right⟩ := k
  cases Except.ok.inj (left.executes.1.symm.trans right.executes.1)
  exact left.executes.2.symm.trans right.executes.2

end Composed

end ViveProofs.Parser.Family
