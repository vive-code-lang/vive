-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Frames
import ViveProofs.ControlFlow.Lifetime
import ViveProofs.Typing.Allocation

/-! Relate the final checked procedure to the frame whose source
    admission supplied its masks. Register allocation may rename
    operands; the instruction positions and ordinary edges agree. -/
namespace ViveProofs.ControlFlow

open Vive.Core Check

private theorem transferred (r : ReadMap) (h : Within n ins) : Within n (r.instruction ins) := by
  cases ins <;> exact h

theorem same_count {o : Admission.Origin} (frame : o.Frame q b) : q.code.size = b.code.size :=
  Typing.Allocation.Allocates.size frame.reads

theorem same_header {o : Admission.Origin} (frame : o.Frame q b)
    (leaf : q.decl.nativeLeaf.isNone) (normal : q.decl.isMethod = false) :
    b.decl.nativeLeaf.isNone ∧ b.decl.isMethod = false := by
  have native := congrArg Proc.nativeLeaf frame.decl
  have method := congrArg Proc.isMethod frame.decl
  change q.decl.nativeLeaf = b.decl.nativeLeaf at native
  change q.decl.isMethod = b.decl.isMethod at method
  exact ⟨native ▸ leaf,method ▸ normal⟩

theorem aligned_frame {o : Admission.Origin} (frame : o.Frame q b) (input : Aligned b.decl b.code) :
    Aligned q.decl q.code := by
  have source := congrArg Proc.body frame.decl
  have labels := congrArg Proc.labels frame.decl
  change q.decl.body = b.decl.body at source
  change q.decl.labels = b.decl.labels at labels
  have width := same_count frame
  refine ⟨⟨width.symm ▸ input.entry,?_⟩,by rw [source,width]; exact input.width,
    ⟨source.symm ▸ input.labelled.entry,by rw [source,labels]; exact input.labelled.labels⟩⟩
  intro ins mem
  obtain ⟨i,found⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨read,mapped⟩ := frame.reads i
  obtain ⟨item,here,rfl⟩ := Option.map_eq_some'.mp (mapped.symm.trans found)
  rw [width]
  exact transferred read (input.edges item (Array.mem_iff_getElem?.mpr ⟨i,here⟩))

theorem read_successors (r : ReadMap) (ins : Instr) :
    (r.instruction ins).successors = ins.successors :=
  Typing.Allocation.successors_eq r ins

theorem same_edges {o : Admission.Origin} (frame : o.Frame q b) (i : Nat) (bound : i < b.code.size) :
    q.code[i]!.successors = b.code[i]!.successors := by
  have valid : i < q.code.size := (same_count frame).symm ▸ bound
  obtain ⟨r,eq⟩ := frame.reads i
  rw [getElem?_pos q.code i valid,getElem?_pos b.code i bound] at eq
  rw [getElem!_pos q.code i valid,getElem!_pos b.code i bound,Option.some.inj eq]
  exact read_successors _ _

/-- The type and forget permission used by the source join. -/
def slotKind (s : Slot) := (s.ty,s.canForget)

private theorem slotKinds (eq : Admission.layout d = Admission.layout e) :
    d.slots.map slotKind = e.slots.map slotKind := by
  have kept (s : Slot) : slotKind (Admission.home s) = slotKind s := by
    unfold Admission.home Admission.unpool
    split <;> rfl
  simpa only [Admission.layout,List.map_map,Function.comp_def,kept] using congrArg (List.map slotKind) eq

theorem input_slots (b : Admission.Body) :
    b.input.slots.map slotKind = b.decl.slots.map slotKind := slotKinds b.layout.symm

theorem frame_slots {o : Admission.Origin} {b : Admission.Body} (frame : o.Frame q b) :
    q.decl.slots.map slotKind = b.input.slots.map slotKind := slotKinds frame.layout

theorem input_width (b : Admission.Body) : b.input.slots.length = b.decl.slots.length :=
  Admission.layout_size b.layout.symm

theorem frame_width {o : Admission.Origin} {b : Admission.Body} (frame : o.Frame q b) :
    q.decl.slots.length = b.input.slots.length := Admission.layout_size frame.layout

end ViveProofs.ControlFlow
