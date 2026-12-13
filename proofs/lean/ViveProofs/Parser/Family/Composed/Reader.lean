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

private theorem explain (task : Task) (h : perform r task s = .ok t) :
    ∃ rows, Trace r task rows ∧ Flow s rows t := by
  cases which : task with
  | copies b env tuples =>
    rw [which] at h
    cases values : tuples with
    | nil =>
      rw [values] at h
      cases h; exact ⟨[],.empty,Output.flow_iff.mp rfl⟩
    | cons v vs =>
      rw [values,cons_eq] at h
      obtain ⟨p,one,remaining⟩ := bind_ok h
      obtain ⟨_,head,pre⟩ := explain _ one
      obtain ⟨_,tail,post⟩ := explain _ remaining
      exact ⟨_,.copy head tail,pre.append post⟩
  | group body env =>
    rw [which,group_eq] at h
    cases site : r.writer.groupSite? body with
    | none =>
      rw [site] at h
      obtain ⟨_,step,flow⟩ := explain _ h
      exact ⟨_,.unmarked site step,flow⟩
    | some n =>
      rw [site] at h
      obtain ⟨_,one,eq⟩ := bind_ok h
      obtain ⟨_,step,flow⟩ := explain _ one
      cases eq
      exact ⟨_,.marked site step,marked_flow flow⟩
  | rows body env i prev =>
    rw [which] at h
    by_cases live : i < body.rows.size
    · rw [step_eq live] at h
      obtain ⟨step,read,more⟩ := bind_ok h
      have chosen := (action_iff live).mp read
      cases step with
      | none =>
        cases site : Vive.Surface.Frame.FamilyAssembly.leafEnd? body.rows i (Vive.Surface.Frame.FamilyOutput.directive body r.writer.mask i) <;>
          simp only [site] at more
        · split at more
          next yes =>
            have advance : i+1 ≤ catalogEnd body i := (FamilyBody.seek_bounds ..).1
            obtain ⟨xs,made,remaining⟩ := bind_ok more
            have left : Flow s xs.toList (s ++ xs) := Array.toList_append
            obtain ⟨_,tail,right⟩ := explain _ remaining
            exact ⟨_,.project live chosen site yes made tail,left.append right⟩
          next ordinary =>
            have advance := step_gt (mask:=r.writer.mask) live
            obtain ⟨p,one,remaining⟩ := bind_ok more
            obtain ⟨_,part,left⟩ := r.emit.mp one
            obtain ⟨_,tail,right⟩ := explain _ remaining
            exact ⟨_,.emit live chosen site ordinary part tail,left.append right⟩
        · have bounds := Staged.leaf_span live site
          obtain ⟨xs,rendered,remaining⟩ := bind_ok more
          have left : Flow s xs (xs.foldl Array.push s) := Output.flow_iff.mp rfl
          obtain ⟨_,tail,right⟩ := explain _ remaining
          exact ⟨_,.assembly live chosen site (Staged.render_iff.mp rendered) tail,left.append right⟩
      | some pair =>
        obtain ⟨stop,op⟩ := pair
        cases op with
        | binding name value =>
          have advance := chosen.progress live
          obtain ⟨_,tail,right⟩ := explain _ more
          exact ⟨_,.local_ live chosen tail,right⟩
        | rows f test =>
          obtain ⟨sub,read,more⟩ := bind_ok more
          have child := nested_iff.mp read
          have bounds := child.smaller (chosen.progress live)
          obtain ⟨_,allowed,more⟩ := bind_ok more
          obtain ⟨_,begin_,more⟩ := bind_ok more
          obtain ⟨_,opening,pre⟩ := begin_iff.mp begin_
          obtain ⟨p,one,remaining⟩ := bind_ok more
          let n := r.writer.site.getD (line body i)
          let group := grouped body r.writer.mask i
          obtain ⟨_,part,left⟩ := explain _ one
          have inside := left.append (close_flow p group n)
          obtain ⟨_,tail,right⟩ := explain _ remaining
          exact ⟨_,.nest live chosen child (r.check.mp allowed) opening part tail,
            (pre.append inside).append right⟩
    · have done := Nat.le_of_not_gt live
      rw [end_eq done] at h
      cases h; exact ⟨[],.end_ done,Output.flow_iff.mp rfl⟩
termination_by task.measure
decreasing_by
  all_goals subst task
  all_goals try subst tuples
  all_goals simp_wf
  all_goals simp only [Task.measure,all,List.length_cons,Nat.sub_zero]
  all_goals first | (apply Prod.Lex.right; omega) | (apply Prod.Lex.left; omega)

theorem perform_iff : perform r task s = .ok t ↔
    ∃ rows, Trace r task rows ∧ Flow s rows t := by
  refine ⟨explain _,?_⟩
  rintro ⟨_,h,flow⟩
  obtain ⟨_,res,done⟩ := h.executes s
  rwa [done.unique flow] at res

theorem Trace.unique (h : Trace r task xs) (k : Trace r task ys) : xs = ys := by
  let s : Buffer := #[]
  obtain ⟨_,res,left⟩ := h.executes s
  obtain ⟨_,out,right⟩ := k.executes s
  cases Except.ok.inj (res.symm.trans out)
  exact left.symm.trans right

end Composed

end ViveProofs.Parser.Family
