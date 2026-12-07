-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Trace

/-! A derivation executes with the stated effects for any incoming
    buffer in its initial arithmetic mode. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Surface.Frame.FamilyOutput (instanceRows instances directive nested emit)
open Output (Flow current marks)

def perform (codes : Codes) (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool) (task : Task) (s : Buffer) :=
  match task with
  | .copies b env vs => vs.foldlM (fun out v => instanceRows codes path fs mask b.body (extend b env v) 0 out) s
  | .rows body env i => instanceRows codes path fs mask body env i s

theorem all_eq : instances codes path fs mask b env s = perform codes path fs mask (all b env) s := by
  rw [instances,←Array.foldlM_toList]
  simp only [extend_eq,perform,all]

theorem cons_eq : perform codes path fs mask (.copies b env (v::vs)) s =
    (perform codes path fs mask (.rows b.body (extend b env v) 0) s >>= perform codes path fs mask (.copies b env vs)) := by
  rw [perform,List.foldlM_cons]; rfl

theorem end_eq (out : body.rows.size ≤ i) : perform codes path fs mask (.rows body env i) s = .ok s := by
  rw [perform,instanceRows,if_pos out]
  rfl

theorem plain_eq (live : i < body.rows.size) (no : ¬Select body mask i) :
    perform codes path fs mask (.rows body env i) s =
      (emit path fs (directive body mask i) body env i s >>= perform codes path fs mask (.rows body env (i+1))) := by
  rw [perform,instanceRows,if_neg (Nat.not_le_of_lt live),pure_bind]
  dsimp only
  rw [if_neg (mt select_iff.mp no)]
  rfl

theorem nest_eq (live : i < body.rows.size) (yes : Select body mask i) :
    perform codes path fs mask (.rows body env i) s = (do
      let sub ← nested codes path body env i
      let mid ← perform codes path fs mask (all sub env) s
      perform codes path fs mask (.rows body env (afterBlock body sub)) (mid.selectMode (line body i) s.arithmetic)) := by
  rw [perform,instanceRows,if_neg (Nat.not_le_of_lt live),pure_bind]
  dsimp only
  rw [if_pos (select_iff.mpr yes)]
  simp only [all_eq]; rfl

theorem Trace.executes (h : Trace codes path fs mask task mode rows) (s : Buffer) (start : s.arithmetic = mode) :
    ∃ t, perform codes path fs mask task s = .ok t ∧ Flow s rows t := by
  induction h generalizing s with
  | empty => exact ⟨s,rfl,Output.flow_iff.mp rfl⟩
  | end_ outside => exact ⟨s,end_eq outside,Output.flow_iff.mp rfl⟩
  | copy item final rest first ih =>
    obtain ⟨p,a,left⟩ := first s start
    rw [←start] at final
    obtain ⟨q,b,right⟩ := ih p (Output.current_unique left.2 final)
    refine ⟨q,?_,left.append right⟩
    rw [cons_eq,a]; exact b
  | @emit i body env mode xs mid ys live no written final rest ih =>
    rw [←start] at written final
    let p := xs.foldl Buffer.add s
    have left : Flow s xs p := Output.flow_iff.mp rfl
    obtain ⟨q,b,right⟩ := ih p (Output.current_unique left.2 final)
    refine ⟨q,?_,left.append right⟩
    rw [plain_eq live no,emit_iff.mpr ⟨_,written,left⟩]; exact b
  | @nest i body sub env mode xs mid ys live yes child inner final rest first ih =>
    obtain ⟨p,a,left⟩ := first s start
    rw [←start] at final
    let n := line body i
    have switch := Output.switch_flow p n mode
    obtain ⟨q,b,right⟩ := ih (p.selectMode n mode) (Output.switch_mode ..)
    refine ⟨q,?_,?_⟩
    · rw [nest_eq live yes,(nested_iff live).mpr child]
      simp only [bind,Except.bind,a,start]
      exact b
    · rw [Output.current_unique left.2 final] at switch
      exact (left.append switch).append right

end Composed

end ViveProofs.Parser.Family
