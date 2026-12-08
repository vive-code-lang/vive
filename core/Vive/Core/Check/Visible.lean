-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Frames

/-! Recover the declaration used to check the body from the public
    declaration of the allocated procedure. The labels have already
    become PCs. Literal pooling assigns final region numbers. -/
namespace Vive.Core.Admission

open Check Result

def frameDecl (d : Proc) := {beforePromising d with labels := []}

private theorem rename_unpool (s : Slot) (n : String) :
    unpool {s with name := n} = {unpool s with name := n} := by
  unfold unpool
  cases b : s.byteLiteral
  · rw [show ({s with name := n} : Slot).byteLiteral = none from b]
  · rename_i v
    rw [show ({s with name := n} : Slot).byteLiteral = some v from b]

@[simp] theorem unpool_name (s : Slot) : (unpool s).name = s.name := by
  unfold unpool
  split <;> rfl

theorem bodyScope_before (d : Proc) :
    beforePromising (ValueInputs.bodyScope d) = ValueInputs.bodyScope (beforePromising d) := by
  unfold beforePromising ValueInputs.bodyScope
  split <;> try rfl
  simp only [pure_bind,pure,bind,Id.run,beforePromising,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [unpool_name]
  split <;> simp [rename_unpool]

@[simp] theorem bodyScope_body (d : Proc) : (ValueInputs.bodyScope d).body = d.body := by
  unfold ValueInputs.bodyScope
  split <;> rfl

@[simp] theorem bodyScope_children (d : Proc) : (ValueInputs.bodyScope d).childWindows = d.childWindows := by
  unfold ValueInputs.bodyScope
  split <;> rfl

@[simp] theorem bodyScope_args (d : Proc) : (ValueInputs.bodyScope d).args.length = d.args.length := by
  unfold ValueInputs.bodyScope
  split
  · rfl
  exact List.length_map _

theorem frameDecl_names (d : Proc) :
    (frameDecl d).slots.map (·.name) = d.slots.map (·.name) := by
  simp only [Proc.slots,frameDecl,beforePromising,List.map_append,List.map_map,Function.comp_def,unpool_name]

theorem Origin.Frame.visible {o : Origin} {b : Body} (frame : o.Frame q b) :
    Admission.frameDecl (ValueInputs.bodyScope q.decl) = Admission.frameDecl b.input := by
  simp only [frameDecl,Body.input,bodyScope_before,frame.decl]

end Vive.Core.Admission
