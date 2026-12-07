-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Run

/-! The two mutually recursive production readers yield precisely
    the ordered trace. The source interval and the remaining tuples
    give a well-founded induction even at arbitrary nesting depth. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Surface.Frame.FamilyOutput (instances)
open Vive.Core.Result (bind_ok)
open Output (Flow)

private theorem explain (task : Task) (h : perform codes path fs mask task s = .ok t) :
    ∃ rows, Trace codes path fs mask task s.arithmetic rows ∧ Flow s rows t := by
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
  | rows body env i =>
    rw [which] at h
    by_cases live : i < body.rows.size
    · by_cases nested : Select body mask i
      · rw [nest_eq live nested] at h
        obtain ⟨sub,read,more⟩ := bind_ok h
        have child := (nested_iff live).mp read
        have bounds := child.smaller live
        obtain ⟨p,one,remaining⟩ := bind_ok more
        let n := line body i
        have switch := Output.switch_flow p n s.arithmetic
        obtain ⟨_,part,left⟩ := explain _ one
        obtain ⟨_,tail,right⟩ := explain _ remaining
        rw [Output.switch_mode] at tail
        exact ⟨_,.nest live nested child part left.2 tail,(left.append switch).append right⟩
      · rw [plain_eq live nested] at h
        obtain ⟨p,one,remaining⟩ := bind_ok h
        obtain ⟨_,part,left⟩ := emit_iff.mp one
        obtain ⟨_,tail,right⟩ := explain _ remaining
        exact ⟨_,.emit live nested part left.2 tail,left.append right⟩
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

theorem perform_iff : perform codes path fs mask task s = .ok t ↔
    ∃ rows, Trace codes path fs mask task s.arithmetic rows ∧ Flow s rows t := by
  refine ⟨explain _,?_⟩
  rintro ⟨_,h,flow⟩
  obtain ⟨_,res,done⟩ := h.executes s rfl
  rwa [done.unique flow] at res

theorem instances_iff : instances codes path fs mask b env s = .ok t ↔
    ∃ rows, Trace codes path fs mask (all b env) s.arithmetic rows ∧ Flow s rows t := by
  rw [all_eq,perform_iff]

theorem Trace.unique (h : Trace codes path fs mask task mode xs) (k : Trace codes path fs mask task mode ys) : xs = ys := by
  let s : Buffer := {arithmetic:=mode}
  obtain ⟨_,res,left⟩ := h.executes s rfl
  obtain ⟨_,out,right⟩ := k.executes s rfl
  cases Except.ok.inj (res.symm.trans out)
  exact left.1.symm.trans right.1

def Built (codes : Codes) (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool) (b : StaticBlock)
    (mode : Vive.Source.ArithmeticMode) (out : Buffer) :=
  Plan codes path fs mask b mode out.rows.toList ∧ Output.current mode out.rows.toList out.arithmetic

theorem built_iff : instances codes path fs mask b {} {arithmetic:=mode} = .ok buf ↔ Built codes path fs mask b mode buf := by
  rw [instances_iff]
  constructor
  · rintro ⟨rows,h,eq,effect⟩
    change buf.rows.toList = rows at eq
    subst rows
    exact ⟨h,effect⟩
  · rintro ⟨h,mode⟩; exact ⟨_,h,rfl,mode⟩

end Composed

end ViveProofs.Parser.Family
