-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Path

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable (p : Pair h c)

/-- Before a shortcut, only a redirected edge can change the label. -/
inductive Aligned : Frame → Frame → Prop where
  | same : Aligned f f
  | entry : Aligned ⟨p.label,s,m⟩ ⟨p.gate.header,s,m⟩

inductive Next : Status → Status → Prop where
  | same : Next out out
  | entry : Next (.running ⟨p.label,s,m⟩) (.running ⟨p.gate.header,s,m⟩)

private abbrev perform (w : Code) (base : Bases) (f : Frame) (stmt : Option Group.Statement) :=
  (Group.perform id (fun _ => none) base w f [] stmt).visible

private theorem ordinary (site : Site p.label p.gate.header a b) (plain : Plain b) :
    Next p (perform h base f a) (perform c base f b) := by
  cases site with
  | same =>
    cases a with
    | none => exact .same
    | some stmt =>
      cases stmt with
      | fault | call => contradiction
      | product move _ =>
        simp only [perform,Group.perform]
        cases Group.product move f.slots <;> exact .same
      | atom b =>
        simp only [perform,Group.perform,id_eq,p.vars]
        cases (b.eval c.worker.vars f.slots f.heap base).getD .undefined <;> exact .same
      | local_ b =>
        simp only [perform,Group.perform,id_eq,p.vars,List.map_nil]
        cases b.eval c.worker.vars f.slots [] base f.heap <;> exact .same
  | jump => exact .entry
  | assign dst expr =>
    simp only [perform,Group.perform,id_eq,p.vars,Block.eval,bind,Option.bind]
    cases expr.eval (lookup c.worker.vars f.slots) with
    | none => exact .same
    | some n =>
      dsimp only
      cases put c.worker.vars f.slots dst n.val with
      | none => exact .same
      | some _ => exact .entry

theorem shared (safe : Safe p base f) : Next p (Bulk.step h base f) (coldStep c base f) := by
  have neq : f.label ≠ p.label := by
    intro eq
    exact safe.1 1 (by simp [Bulk.cold,iterate,coldStep,Group.step,Group.perform,Group.Next.visible,eq,p.cold])
  simp only [Bulk.step,p.parsed,if_neg neq]
  exact ordinary p (p.site _ neq) (p.plain _)

theorem enter (safe : Safe p base ⟨p.gate.header,s,m⟩) :
    ∃ f, Bulk.step h base ⟨p.label,s,m⟩ = .running f ∧ Path c base ⟨p.gate.header,s,m⟩ f := by
  obtain ⟨f,hit,path⟩ := safe.2 0 _ rfl rfl p.label
  exact ⟨f,by simp [Bulk.step,p.parsed,p.vars,hit],path⟩

theorem ordinaryStep (safe : Safe p base f) :
    (∃ x y, Bulk.step h base f = .running x ∧ coldStep c base f = .running y ∧
      Aligned p x y ∧ Safe p base y) ∨
    ∃ ok s m, Bulk.step h base f = .returned ok s m ∧ coldStep c base f = .returned ok s m := by
  have rel := shared p safe
  have go : ∀ y, coldStep c base f = .running y → Safe p base y := by
    intro y e
    exact safe.after (k := 1) (by simp [Bulk.cold,iterate,e])
  have defined : coldStep c base f ≠ .undefined := fun eq => safe.1 1 (by simp [Bulk.cold,iterate,eq])
  have normal : ∀ s m, coldStep c base f ≠ .fault s m := fun _ _ => step_noFault p
  generalize Bulk.step h base f = x at *
  generalize coldStep c base f = y at *
  cases rel with
  | entry => exact .inl ⟨_,_,rfl,rfl,.entry,go _ rfl⟩
  | same =>
    cases x with
    | running => exact .inl ⟨_,_,rfl,rfl,.same,go _ rfl⟩
    | returned => exact .inr ⟨_,_,_,rfl,rfl⟩
    | fault => exact (normal _ _ rfl).elim
    | undefined => exact (defined rfl).elim

end ViveProofs.Renderer.Objects.Bulk
