-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Trace

/-! A derivation executes with the stated effects for any incoming
    buffer in its initial arithmetic mode. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.FamilyOutput (InstanceScope)
namespace Composed
open Vive.Surface.Frame.FamilyOutput (selectionRows selections copyRows directive nested relativeRows enter dedent)
open Output (Flow current marks)

def beginBlock (r : Rules) (body : FamilyBody) (env : InstanceScope) (i : Nat) (s : Buffer) :=
  if grouped body r.writer.mask i then r.writer.put (directive body r.writer.mask i) body env i s else pure s

theorem begin_iff : beginBlock r body env i s = .ok t ↔
    ∃ rows, Opening r body env i s.arithmetic rows ∧ Flow s rows t := by
  unfold beginBlock Opening
  split
  · exact r.emit
  · simp [←Output.flow_iff,pure,Except.pure]

def endBlock (group : Bool) (n : Nat) (s : Buffer) :=
  if group then s.add (Vive.Surface.Frame.FamilyOutput.dedent n) else s

theorem close_flow (s : Buffer) (group n) : Flow s (closing group n) (endBlock group n s) := by
  apply Output.flow_iff.mp
  cases group <;> rfl

def perform (r : Rules) (task : Task) (s : Buffer) :=
  match task with
  | .copies b env vs => vs.foldlM (fun out v => copyRows r.writer b.body (relativeRows b.body)
      (extend b env v) (r.writer.groupSite? b.body (!b.family.names.isEmpty)) out) s
  | .group body env fresh => copyRows r.writer body (relativeRows body) env (r.writer.groupSite? body fresh) s
  | .rows body env i prev => selectionRows r.writer body (relativeRows body) env i s prev

theorem all_eq {r : Rules} : selections r.writer b env s = perform r (all b env) s := by
  rw [selections,←Array.foldlM_toList,Array.toList_zipIdx]
  rfl

theorem cons_eq : perform r (.copies b env (v::vs)) s =
    (perform r (.group b.body (extend b env v) (!b.family.names.isEmpty)) s >>= perform r (.copies b env vs)) := by
  rw [perform,List.foldlM_cons]; rfl

theorem group_eq : perform r (.group body env fresh) s =
    match r.writer.groupSite? body fresh with
    | none => perform r (.rows body env 0 none) s
    | some n => do
      let rows ← perform r (.rows body env 0 none) (s.add (enter n))
      return (rows.add (dedent n)).selectMode n s.arithmetic := by
  rw [perform]
  cases r.writer.groupSite? body fresh <;> rw [copyRows] <;> first | rfl | simp

theorem marked_flow (body : Flow (s.add (enter n)) xs mid) :
    Flow s ((([enter n] ++ xs) ++ [dedent n]) ++ marks n mid.arithmetic s.arithmetic)
      ((mid.add (dedent n)).selectMode n s.arithmetic) := by
  have first : Flow s [enter n] (s.add (enter n)) := Output.flow_iff.mp rfl
  have last : Flow mid [dedent n] (mid.add (dedent n)) := Output.flow_iff.mp rfl
  exact ((first.append body).append last).append (Output.switch_flow _ _ _)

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
        let start ← beginBlock r body env i s
        let mid ← perform r (all sub env) start
        let n := r.writer.site.getD (line body i)
        let after := endBlock (grouped body r.writer.mask i) n mid
        perform r (.rows body env (afterBlock body sub) test) (after.selectMode n s.arithmetic)) := by
  rw [perform,selectionRows,if_neg (Nat.not_le_of_lt live),pure_bind]
  simp only [all_eq,beginBlock,grouped]
  by_cases h : Vive.Source.Bodies.isNamespace (directive body r.writer.mask i) <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem Trace.executes (h : Trace r task mode rows) (s : Buffer) (start : s.arithmetic = mode) :
    ∃ t, perform r task s = .ok t ∧ Flow s rows t := by
  induction h generalizing s with
  | empty => exact ⟨s,rfl,Output.flow_iff.mp rfl⟩
  | end_ outside => exact ⟨s,end_eq outside,Output.flow_iff.mp rfl⟩
  | unmarked no _ ih =>
    rw [group_eq,no]
    exact ih s start
  | @marked body fresh n env prior xs mid yes _ final ih =>
    obtain ⟨p,ok,flow⟩ := ih (s.add (enter n)) start
    have finish : p.arithmetic = mid := Output.current_unique flow.2 (start ▸ final)
    refine ⟨_,?_,by rw [←finish,←start]; exact marked_flow flow⟩
    simp only [group_eq,yes,ok,bind,Except.bind,pure,Except.pure]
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
  | @nest i body env prev lo f test sub mode before seed xs mid ys live yes child allowed opening entered inner final rest first ih =>
    rw [←start] at opening entered
    let init := before.foldl Buffer.add s
    have pre : Flow s before init := Output.flow_iff.mp rfl
    have open_ := begin_iff.mpr ⟨_,opening,pre⟩
    have initial := Output.current_unique pre.2 entered
    obtain ⟨p,a,left⟩ := first init initial
    let n := r.writer.site.getD (line body i)
    let group := grouped body r.writer.mask i
    let done := endBlock group n p
    have inner := left.append (close_flow p group n)
    have switch := Output.switch_flow done n mode
    obtain ⟨q,b,right⟩ := ih (done.selectMode n mode) (Output.switch_mode ..)
    refine ⟨q,?_,?_⟩
    · rw [step_eq live,(action_iff live).mpr yes]
      simp only [bind,Except.bind,nested_iff.mpr child,r.check.mpr allowed,open_,a,start]
      exact b
    · rw [←initial] at final
      have finish : done.arithmetic = mid := Output.current_unique inner.2 final
      rw [finish] at switch
      exact ((pre.append inner).append switch).append right

end Composed

end ViveProofs.Parser.Family
