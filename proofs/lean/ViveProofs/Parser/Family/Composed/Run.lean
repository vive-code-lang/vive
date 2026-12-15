-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Trace

/-! Each derivation advances a declaration prefix and appends its rows. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (catalogDirective Buffer State)
open Vive.Surface.Frame.FamilyOutput (InstanceScope catalogEnd)
namespace Composed
open Vive.Surface.Frame.FamilyOutput (selectionRows selections copyRows closeCopy directive relativeRows Writer BodyView bodyView enter dedent)
open Output (Flow)

def beginBlock (r : Rules) (codes : Codes) (body : FamilyBody) (env : InstanceScope) (i : Nat) (s : Buffer) :=
  if grouped body r.writer.mask i then r.writer.put codes (directive body r.writer.mask i) body env i s else pure s

theorem begin_iff : beginBlock r codes body env i s = .ok t ↔
    ∃ rows, Opening r codes body env i s.size rows ∧ Flow s rows t := by
  unfold beginBlock Opening
  split
  · exact r.emit
  · simp [←Output.flow_iff,pure,Except.pure]

theorem close_flow (s : State) (group n) : Flow s.rows (closing group n) (endBlock group n s).rows := by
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

def walk (r : Rules) (task : Task) (s : State) :=
  match task with
  | .copies b env vs => vs.foldlM (fun out v => copyRows r.writer b.body (bodyView r.writer b.body)
      (extend b env v) (r.writer.site.getD (b.body.first+1)) out) s
  | .group body env => copyRows r.writer body (bodyView r.writer body) env (r.writer.site.getD (body.first+1)) s
  | .rows body env i prev => selectionRows r.writer body (bodyView r.writer body) env i s prev

theorem all_eq {r : Rules} : selections r.writer b env s = walk r (all b env) s := by
  rw [selections,bodyView_eq]
  rfl

theorem cons_eq : walk r (.copies b env (v::vs)) s =
    (walk r (.group b.body (extend b env v)) s >>= walk r (.copies b env vs)) := by
  rw [walk,List.foldlM_cons]; rfl

theorem group_eq : walk r (.group body env) s = do
    let n := r.writer.site.getD (body.first+1)
    let rows ← walk r (.rows body env 0 none) (s.push (enter n))
    return rows.boundary (closeCopy n (s.rows.size+1)) := by
  rw [walk,copyRows]; rfl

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

theorem end_eq (out : body.rows.size ≤ i) : walk r (.rows body env i prev) s = .ok s := by
  rw [walk,selectionRows,if_pos out]
  rfl

theorem step_eq {r : Rules} (live : i < body.rows.size) :
    walk r (.rows body env i prev) s = (do
      let books ← s.read r.writer.root (r.writer.catalogView body env i).head (Vive.Surface.Frame.FamilyOutput.bodyView r.writer body) i
      let scope := r.writer.atBooks books
      match ← scope.action (directive body scope.mask i) body env i prev with
      | none =>
        match Vive.Surface.Frame.FamilyAssembly.leafEnd? body.rows i (directive body r.writer.mask i) with
        | some stop =>
          let rows ← Vive.Surface.Frame.FamilyAssembly.render (scope.assembly body env i stop) ""
          walk r (.rows body env stop none) ⟨rows.foldl Array.push s.rows,books⟩
        | none =>
          if catalogDirective (r.writer.catalogView body env i).head then
            let stop := catalogEnd body i
            let rows ← scope.catalog body env i stop
            walk r (.rows body env stop none) ⟨s.rows ++ rows,books.publish r.writer.root rows⟩
          else
            let next ← r.writer.put books.codes (directive body r.writer.mask i) body env i s.rows
            walk r (.rows body env (afterRow body r.writer.mask i) (sibling body i prev)) ⟨next,books.emitted r.writer.root next⟩
      | some (stop, .binding key value) =>
        walk r (.rows body (env.insert key value) stop none) ⟨s.rows,books⟩
      | some (first, .rows f test) =>
        let sub ← nested r.writer.path body (relativeRows body) first f
        r.writer.check sub.body
        let start ← beginBlock r books.codes body env i s.rows
        let mid ← walk r (all sub env) ⟨start,books⟩
        let n := r.writer.site.getD (line body i)
        let after := endBlock (grouped body r.writer.mask i) n mid
        walk r (.rows body env (afterBlock body sub) test) after) := by
  rw [walk,selectionRows,if_neg (Nat.not_le_of_lt live),pure_bind]
  simp only [all_eq,beginBlock,grouped,view_child,bind_assoc,pure_bind]
  by_cases h : Vive.Source.Bodies.isNamespace (directive body r.writer.mask i) <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> rfl

attribute [local irreducible] Vive.Source.RowHead.after? in
theorem Walk.executes (h : Walk r task s t rows) :
    walk r task s = .ok t ∧ Flow s.rows rows t.rows := by
  induction h with
  | empty => exact ⟨rfl,Output.flow_iff.mp rfl⟩
  | end_ outside => exact ⟨end_eq outside,Output.flow_iff.mp rfl⟩
  | marked _ ih =>
    refine ⟨?_,marked_flow ih.2⟩
    simp only [group_eq,ih.1,bind,Except.bind,pure,Except.pure]
  | copy _ _ first ih =>
    refine ⟨?_,first.2.append ih.2⟩
    rw [cons_eq,first.1]; exact ih.1
  | assembly live entered no site written _ ih =>
    refine ⟨?_,(Output.flow_iff.mp rfl).append ih.2⟩
    dsimp only [ReadsPrefix] at entered
    simp only [step_eq live,entered,(action_iff live).mpr no,site,bind,Except.bind,Staged.render_iff.mpr written]
    exact ih.1
  | project live entered no single yes made _ ih =>
    refine ⟨?_,Flow.append Array.toList_append ih.2⟩
    dsimp only [ReadsPrefix] at entered
    simp only [step_eq live,entered,(action_iff live).mpr no,single,if_pos yes,made,bind,Except.bind]
    exact ih.1
  | emit live entered no single ordinary written add _ ih =>
    refine ⟨?_,add.append ih.2⟩
    dsimp only [ReadsPrefix] at entered
    simp only [step_eq live,entered,(action_iff live).mpr no,single,if_neg ordinary,bind,Except.bind,r.emit.mpr ⟨_,written,add⟩]
    exact ih.1
  | local_ live entered use_ _ ih =>
    dsimp only [ReadsPrefix] at entered
    rw [step_eq live,entered]
    simp only [bind,Except.bind,(action_iff live).mpr use_]
    exact ih
  | nest live entered yes child allowed opening pre _ _ first ih =>
    refine ⟨?_,(pre.append (first.2.append (close_flow _ _ _))).append ih.2⟩
    dsimp only [ReadsPrefix] at entered
    simp only [step_eq live,entered,(action_iff live).mpr yes,bind,Except.bind,nested_iff.mpr child,
      r.check.mpr allowed,begin_iff.mpr ⟨_,opening,pre⟩,first.1]
    exact ih.1

end Composed

end ViveProofs.Parser.Family
