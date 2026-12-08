-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Trace

/-! A derivation executes with the stated effects for any incoming
    buffer in its initial arithmetic mode. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Surface.Frame.FamilyOutput (selectionRows selections directive nested relativeRows)
open Output (Flow current marks)

def perform (r : Rules) (task : Task) (s : Buffer) :=
  match task with
  | .copies b env vs => vs.foldlM (fun out v => selectionRows r.writer b.body (relativeRows b.body) (extend b env v) 0 out none) s
  | .rows body env i prev => selectionRows r.writer body (relativeRows body) env i s prev

theorem all_eq {r : Rules} : selections r.writer b env s = perform r (all b env) s := by
  rw [selections,←Array.foldlM_toList]
  simp only [extend_eq,perform,all]

theorem cons_eq : perform r (.copies b env (v::vs)) s =
    (perform r (.rows b.body (extend b env v) 0 none) s >>= perform r (.copies b env vs)) := by
  rw [perform,List.foldlM_cons]; rfl

theorem end_eq (out : body.rows.size ≤ i) : perform r (.rows body env i prev) s = .ok s := by
  rw [perform,selectionRows,if_pos out]
  rfl

theorem step_eq {r : Rules} (live : i < body.rows.size) :
    perform r (.rows body env i prev) s = (do
      match ← r.writer.action (directive body r.writer.mask i) body env i prev with
      | none =>
        match Vive.Surface.Frame.FamilyAssembly.leafEnd? body.rows i (directive body r.writer.mask i) with
        | some stop =>
          let rows ← Vive.Surface.Frame.FamilyAssembly.render (r.writer.assembly body env i stop) ""
          perform r (.rows body env stop none) (rows.foldl Buffer.add s)
        | none =>
          let next ← r.writer.put (directive body r.writer.mask i) body env i s
          perform r (.rows body env (i+1) (sibling body i prev)) next
      | some (_, .binding key value) =>
        perform r (.rows body (env.insert key value) (i+1) none) s
      | some (first, .rows f test) =>
        let sub ← nested r.writer.path body (relativeRows body) first f
        r.writer.check sub.body
        let mid ← perform r (all sub env) s
        perform r (.rows body env (afterBlock body sub) test)
          (mid.selectMode (r.writer.site.getD (line body i)) s.arithmetic)) := by
  rw [perform,selectionRows,if_neg (Nat.not_le_of_lt live),pure_bind]
  simp only [all_eq]
  rfl

theorem Trace.executes (h : Trace r task mode rows) (s : Buffer) (start : s.arithmetic = mode) :
    ∃ t, perform r task s = .ok t ∧ Flow s rows t := by
  induction h generalizing s with
  | empty => exact ⟨s,rfl,Output.flow_iff.mp rfl⟩
  | end_ outside => exact ⟨s,end_eq outside,Output.flow_iff.mp rfl⟩
  | copy item final rest first ih =>
    obtain ⟨p,a,left⟩ := first s start
    rw [←start] at final
    obtain ⟨q,b,right⟩ := ih p (Output.current_unique left.2 final)
    refine ⟨q,?_,left.append right⟩
    rw [cons_eq,a]; exact b
  | @assembly i body env prev stop xs mode mid ys live no site written final rest ih =>
    rw [←start] at final
    have left : Flow s xs (xs.foldl Buffer.add s) := Output.flow_iff.mp rfl
    obtain ⟨q,b,right⟩ := ih _ (Output.current_unique left.2 final)
    refine ⟨q,?_,left.append right⟩
    simp only [step_eq live,(action_iff live).mpr no,site,bind,Except.bind,Staged.render_iff.mpr written]
    exact b
  | @emit i body env prev mode xs mid ys live no single written final rest ih =>
    rw [←start] at written final
    let p := xs.foldl Buffer.add s
    have left : Flow s xs p := Output.flow_iff.mp rfl
    obtain ⟨q,b,right⟩ := ih p (Output.current_unique left.2 final)
    refine ⟨q,?_,left.append right⟩
    simp only [step_eq live,(action_iff live).mpr no,single,bind,Except.bind,r.emit.mpr ⟨_,written,left⟩]
    exact b
  | local_ live use_ _ ih =>
    rw [step_eq live,(action_iff live).mpr use_]
    exact ih s start
  | @nest i body env prev lo f test sub mode xs mid ys live yes child allowed inner final rest first ih =>
    obtain ⟨p,a,left⟩ := first s start
    rw [←start] at final
    let n := r.writer.site.getD (line body i)
    have switch := Output.switch_flow p n mode
    obtain ⟨q,b,right⟩ := ih (p.selectMode n mode) (Output.switch_mode ..)
    refine ⟨q,?_,?_⟩
    · rw [step_eq live,(action_iff live).mpr yes]
      simp only [bind,Except.bind,nested_iff.mpr child,r.check.mpr allowed,a,start]
      exact b
    · rw [Output.current_unique left.2 final] at switch
      exact (left.append switch).append right

end Composed

end ViveProofs.Parser.Family
