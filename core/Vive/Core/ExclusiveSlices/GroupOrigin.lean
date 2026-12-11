-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices
import Vive.Core.Result.Lists

/-! Preserve the two ways a successful group can be built. Ordinary
    procedures only rewrite their rows. Scoped procedures introduce a
    backing, private bounds and optional adapters for the same frame. -/
namespace Vive.Core.ExclusiveSlices
open Result

inductive BoundInputs (d : Proc) : Proc → Prop where
  | same : BoundInputs d d
  | copied (run : ValueInputs.addGenerated d names = .ok v) : BoundInputs d v

theorem BoundInputs.shape (h : BoundInputs d v) :
    v = {d with locals := v.locals, body := v.body, labels := v.labels,
                yes := v.yes, no := v.no, valueInputs := v.valueInputs} := by
  cases h with
  | same => rfl
  | copied run =>
    obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok run
    cases done; rfl

def Rewritten records scope ids edits n (d : Proc) spans rows :=
  d.body.mapM (fun l => Check.atSource l.location (lowerLine records scope ids edits n d spans l)) = .ok rows

structure ChildFrame.Layout (f : ChildFrame) (d : Proc) (windows : List ChildWindow) : Prop where
  leaf : d.nativeLeaf = none
  locals : ¬d.locals.any (fun s => (element? s.ty).isSome)
  count : (children d).length = 1 ∨ (children d).length = 2
  spans : f.spans.length = (children d).length
  windows : windows.length = (children d).length

inductive GroupOrigin (records : List Record) (scope : ProcedureScope) (ids : List (String × String))
    (edits : EditTargets) (n : Names) (d : Proc) : Group → Prop where
  | ordinary (plain : (children d).isEmpty) (read : Rewritten records scope ids edits n d [] rows) :
      GroupOrigin records scope ids edits n d ⟨{d with body := rows},[]⟩
  | child (f : ChildFrame) {forms : List PairForm} {windows : List ChildWindow}
      (layout : f.Layout d windows)
      (read : Rewritten records scope ids edits n d f.spans rows)
      (inputs : BoundInputs (f.worker d n rows) worker) :
      GroupOrigin records scope ids edits n d
        ⟨{worker with childWindows := windows},forms.map fun k => (f.wrapper d n k).install d⟩

theorem group_origin (ok : lowerProc records scope ids edits n pairs bound d = .ok group) :
    GroupOrigin records scope ids edits n d group := by
  simp only [lowerProc,pure_bind] at ok
  split at ok <;> try contradiction
  rename_i legal
  simp only [Bool.or_eq_true,not_or] at legal
  obtain ⟨_,_,ok⟩ := bind_ok ok
  split at ok
  · obtain ⟨_,read,ok⟩ := bind_ok ok
    cases ok
    exact .ordinary (by assumption) read
  split at ok <;> try contradiction
  rename_i local_
  have leaf : d.nativeLeaf = none := by simpa using local_
  split at ok <;> try contradiction
  rename_i elem _
  obtain ⟨spans,choose,ok⟩ := bind_ok ok
  have count : ((children d).length = 1 ∨ (children d).length = 2) ∧ spans.length = (children d).length := by
    split at choose
    · rename_i x eq
      cases Except.ok.inj choose; simp [eq]
    · rename_i x y eq
      split at choose <;> try contradiction
      cases Except.ok.inj choose; simp [eq]
    · contradiction
  obtain ⟨_,_,ok⟩ := bind_ok ok
  split at ok <;> try contradiction
  rename_i name _
  obtain ⟨rows,read,ok⟩ := bind_ok ok
  obtain ⟨worker,mark,ok⟩ := bind_ok ok
  let f : ChildFrame := ⟨name,elem,spans⟩
  have inputs : BoundInputs (f.worker d n rows) worker := by
    split at mark
    · exact .copied (of_mapError mark)
    · cases mark; exact .same
  obtain ⟨windows,win,ok⟩ := bind_ok ok
  cases ok
  exact .child f ⟨leaf,legal.2,count.1,count.2,(mapM_length win).trans count.2⟩ read inputs

end Vive.Core.ExclusiveSlices
