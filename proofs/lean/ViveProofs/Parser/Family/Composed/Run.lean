-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Trace

/-! A derivation executes with the stated effects for any incoming
    sequence of previously expanded rows. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.FamilyOutput (InstanceScope catalogEnd)
namespace Composed
open Vive.Surface.Frame.FamilyOutput (selectionRows selections copyRows closeCopy directive relativeRows Writer BodyView bodyView enter dedent)
open Output (Flow)

def beginBlock (r : Rules) (body : FamilyBody) (env : InstanceScope) (i : Nat) (s : Buffer) :=
  if grouped body r.writer.mask i then r.writer.put (directive body r.writer.mask i) body env i s else pure s

theorem begin_iff : beginBlock r body env i s = .ok t ↔
    ∃ rows, Opening r body env i rows ∧ Flow s rows t := by
  unfold beginBlock Opening
  split
  · exact r.emit
  · simp [←Output.flow_iff,pure,Except.pure]

def endBlock (group : Bool) (n : Nat) (s : Buffer) :=
  if group then s.push (Vive.Surface.Frame.FamilyOutput.dedent n) else s

theorem close_flow (s : Buffer) (group n) : Flow s (closing group n) (endBlock group n s) := by
  apply Output.flow_iff.mp
  cases group <;> rfl

/-- Reuse preserves both readers, including failures while reading
    a header or validating a child block. -/
theorem bodyView_eq (w body repeated) : bodyView w body repeated = bodyView w body := by
  cases repeated
  · rfl
  · simp only [bodyView,Bool.false_eq_true,if_false,if_true]
    congr 1 <;> funext i
    · simp only [Vive.Surface.Frame.CodeProjection.RowIndex.deferred,Thunk.get,Projection.headers_eq]
    · simp only [Vive.Surface.Frame.CodeProjection.RowIndex.value,Thunk.get,Projection.index_eq]

theorem view_child (w : Writer) (body first f) : (bodyView w body).nested first f = do
    let sub ← nested w.path body (relativeRows body) first f
    w.check sub.body
    return sub := by
  simp [bodyView,BodyView.nested,nested,bind_assoc]

def perform (r : Rules) (task : Task) (s : Buffer) :=
  match task with
  | .copies b env vs => vs.foldlM (fun out v => copyRows r.writer b.body (bodyView r.writer b.body)
      (extend b env v) (r.writer.site.getD (b.body.first+1)) out) s
  | .group body env => copyRows r.writer body (bodyView r.writer body) env (r.writer.site.getD (body.first+1)) s
  | .rows body env i prev => selectionRows r.writer body (bodyView r.writer body) env i s prev

theorem all_eq {r : Rules} : selections r.writer b env s = perform r (all b env) s := by
  rw [selections,bodyView_eq,←Array.foldlM_toList,Array.toList_zipIdx]
  rfl

theorem cons_eq : perform r (.copies b env (v::vs)) s =
    (perform r (.group b.body (extend b env v)) s >>= perform r (.copies b env vs)) := by
  rw [perform,List.foldlM_cons]; rfl

theorem group_eq : perform r (.group body env) s = do
    let n := r.writer.site.getD (body.first+1)
    let rows ← perform r (.rows body env 0 none) (s.push (enter n))
    return closeCopy n (s.size+1) rows := by
  rw [perform,copyRows]; rfl

theorem marked_flow (body : Flow (s.push (enter n)) xs mid) :
    Flow s (enclosed n xs) (closeCopy n (s.size+1) mid) := by
  have size := congrArg List.length body
  cases xs with
  | nil =>
    have eq := Output.flow_iff.mpr body
    simp [closeCopy,enclosed,Flow,←eq]
  | cons row rest =>
    have extra : mid.size ≠ s.size+1 := by simp at size; omega
    simp only [closeCopy,beq_iff_eq,extra,if_false]
    exact ((Output.push_flow s (enter n)).append body).append (Output.push_flow mid (dedent n))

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
          perform r (.rows body env stop none) (rows.foldl Array.push s)
        | none =>
          if projected body r.writer.mask i then
            let stop := catalogEnd body i
            let rows ← r.writer.project body env i stop
            perform r (.rows body env stop none) (s ++ rows)
          else
            let next ← r.writer.put (directive body r.writer.mask i) body env i s
            perform r (.rows body env (afterRow body r.writer.mask i) (sibling body i prev)) next
      | some (stop, .binding key value) =>
        perform r (.rows body (env.insert key value) stop none) s
      | some (first, .rows f test) =>
        let sub ← nested r.writer.path body (relativeRows body) first f
        r.writer.check sub.body
        let start ← beginBlock r body env i s
        let mid ← perform r (all sub env) start
        let n := r.writer.site.getD (line body i)
        let after := endBlock (grouped body r.writer.mask i) n mid
        perform r (.rows body env (afterBlock body sub) test) after) := by
  rw [perform,selectionRows,if_neg (Nat.not_le_of_lt live),pure_bind]
  simp only [all_eq,beginBlock,grouped,view_child,bind_assoc,pure_bind]
  by_cases h : Vive.Source.Bodies.isNamespace (directive body r.writer.mask i) <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem Trace.executes (h : Trace r task rows) (s : Buffer) :
    ∃ t, perform r task s = .ok t ∧ Flow s rows t := by
  induction h generalizing s with
  | empty => exact ⟨s,rfl,Output.flow_iff.mp rfl⟩
  | end_ outside => exact ⟨s,end_eq outside,Output.flow_iff.mp rfl⟩
  | @marked body env xs _ ih =>
    obtain ⟨p,ok,flow⟩ := ih (s.push (enter (r.writer.site.getD (body.first+1))))
    refine ⟨_,?_,marked_flow flow⟩
    simp only [group_eq,ok,bind,Except.bind,pure,Except.pure]
  | copy item rest first ih =>
    obtain ⟨p,a,left⟩ := first s
    obtain ⟨q,b,right⟩ := ih p
    refine ⟨q,?_,left.append right⟩
    rw [cons_eq,a]; exact b
  | @assembly i body env prev stop xs ys live no site written rest ih =>
    have left : Flow s xs (xs.foldl Array.push s) := Output.flow_iff.mp rfl
    obtain ⟨q,b,right⟩ := ih (xs.foldl Array.push s)
    refine ⟨q,?_,left.append right⟩
    simp only [step_eq live,(action_iff live).mpr no,site,bind,Except.bind,Staged.render_iff.mpr written]
    exact b
  | @project i body env prev xs ys live no single yes made rest ih =>
    have left : Flow s xs.toList (s ++ xs) := Array.toList_append
    obtain ⟨q,b,right⟩ := ih (s ++ xs)
    refine ⟨q,?_,left.append right⟩
    simp only [step_eq live,(action_iff live).mpr no,single,if_pos yes,made,bind,Except.bind]
    exact b
  | @emit i body env prev xs ys live no single ordinary written rest ih =>
    let p := xs.foldl Array.push s
    have left : Flow s xs p := Output.flow_iff.mp rfl
    obtain ⟨q,b,right⟩ := ih p
    refine ⟨q,?_,left.append right⟩
    simp only [step_eq live,(action_iff live).mpr no,single,if_neg ordinary,bind,Except.bind,r.emit.mpr ⟨_,written,left⟩]
    exact b
  | local_ live use_ _ ih =>
    rw [step_eq live,(action_iff live).mpr use_]
    exact ih s
  | @nest i body env prev lo f test sub before xs ys live yes child allowed opening inner rest first ih =>
    let init := before.foldl Array.push s
    have pre : Flow s before init := Output.flow_iff.mp rfl
    have open_ := begin_iff.mpr ⟨_,opening,pre⟩
    obtain ⟨p,a,left⟩ := first init
    let n := r.writer.site.getD (line body i)
    let group := grouped body r.writer.mask i
    let done := endBlock group n p
    have inner := left.append (close_flow p group n)
    obtain ⟨q,b,right⟩ := ih done
    refine ⟨q,?_,(pre.append inner).append right⟩
    rw [step_eq live,(action_iff live).mpr yes]
    simp only [bind,Except.bind,nested_iff.mpr child,r.check.mpr allowed,open_,a]
    exact b

end Composed

end ViveProofs.Parser.Family
