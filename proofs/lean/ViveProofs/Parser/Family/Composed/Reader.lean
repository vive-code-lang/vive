-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Run

/-! The mutually recursive production readers yield precisely
    the ordered trace. The source interval and the remaining tuples
    give a well-founded induction even at arbitrary nesting depth. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Core.Result (bind_ok)
open Output (Flow)

private theorem explain (task : Task) (h : perform r task s = .ok t) :
    ∃ rows, Trace r task s.arithmetic rows ∧ Flow s rows t := by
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
      exact ⟨_,.copy head pre.2 tail,pre.append post⟩
  | group body env fresh =>
    rw [which,group_eq] at h
    cases site : r.writer.groupSite? body fresh with
    | none =>
      rw [site] at h
      obtain ⟨_,step,flow⟩ := explain _ h
      exact ⟨_,.unmarked site step,flow⟩
    | some n =>
      rw [site] at h
      obtain ⟨_,one,eq⟩ := bind_ok h
      obtain ⟨_,step,flow⟩ := explain _ one
      cases eq
      exact ⟨_,.marked site step flow.2,marked_flow flow⟩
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
        · obtain ⟨p,one,remaining⟩ := bind_ok more
          obtain ⟨_,part,left⟩ := r.emit.mp one
          obtain ⟨_,tail,right⟩ := explain _ remaining
          exact ⟨_,.emit live chosen site part left.2 tail,left.append right⟩
        · have bounds := Staged.leaf_span live site
          obtain ⟨xs,rendered,remaining⟩ := bind_ok more
          have left : Flow s xs (xs.foldl Buffer.add s) := Output.flow_iff.mp rfl
          obtain ⟨_,tail,right⟩ := explain _ remaining
          exact ⟨_,.assembly live chosen site (Staged.render_iff.mp rendered) left.2 tail,left.append right⟩
      | some pair =>
        obtain ⟨stop,op⟩ := pair
        cases op with
        | binding name value =>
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
          have switch := Output.switch_flow (endBlock group n p) n s.arithmetic
          obtain ⟨_,part,left⟩ := explain _ one
          have inside := left.append (close_flow p group n)
          obtain ⟨_,tail,right⟩ := explain _ remaining
          rw [Output.switch_mode] at tail
          exact ⟨_,.nest live chosen child (r.check.mp allowed) opening pre.2 part inside.2 tail,
            ((pre.append inside).append switch).append right⟩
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
    ∃ rows, Trace r task s.arithmetic rows ∧ Flow s rows t := by
  refine ⟨explain _,?_⟩
  rintro ⟨_,h,flow⟩
  obtain ⟨_,res,done⟩ := h.executes s rfl
  rwa [done.unique flow] at res

theorem Trace.unique (h : Trace r task mode xs) (k : Trace r task mode ys) : xs = ys := by
  let s : Buffer := {arithmetic:=mode}
  obtain ⟨_,res,left⟩ := h.executes s rfl
  obtain ⟨_,out,right⟩ := k.executes s rfl
  cases Except.ok.inj (res.symm.trans out)
  exact left.1.symm.trans right.1

end Composed

end ViveProofs.Parser.Family
