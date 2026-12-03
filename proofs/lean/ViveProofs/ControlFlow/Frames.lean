-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Origin
import ViveProofs.ControlFlow.Lifetime

/-! Relate the final checked procedure to the frame whose source
    admission supplied its masks. Register allocation may rename
    operands; the instruction positions and ordinary edges agree. -/
namespace ViveProofs.ControlFlow

open Vive.Core Check

private theorem transferred (r : ReadMap) (h : Within n ins) : Within n (r.instruction ins) := by
  cases ins <;> exact h

theorem same_count {o : Admission.Origin} (frame : o.Frame q b) : q.code.size = b.code.size := by
  have both (i : Nat) : q.code[i]? = none ↔ b.code[i]? = none := by
    obtain ⟨r,eq⟩ := frame.reads i
    rw [eq]; simp
  simp only [Array.getElem?_eq_none_iff] at both
  have := both q.code.size
  have := both b.code.size
  omega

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

private theorem read_can (r : ReadMap) (op : Op) :
    (r.operation op).canTakeFailure = op.canTakeFailure := by
  cases op <;> try rfl
  case destination op | object op | host op | protocol op | bank op => cases op <;> try rfl
  case scalar d expr =>
    cases expr <;> try rfl
    case fromBits width val => cases width <;> rfl
  case divmod a b lhs rhs => cases rhs <;> rfl
  case compactOpen a b arg => cases arg <;> rfl

theorem read_successors (r : ReadMap) (ins : Instr) :
    (r.instruction ins).successors = ins.successors := by
  cases ins <;> simp [ReadMap.instruction,Instr.successors,Instr.edges,read_can]

theorem same_edges {o : Admission.Origin} (frame : o.Frame q b) (i : Nat) (bound : i < b.code.size) :
    q.code[i]!.successors = b.code[i]!.successors := by
  have valid : i < q.code.size := (same_count frame).symm ▸ bound
  obtain ⟨r,eq⟩ := frame.reads i
  rw [getElem?_pos q.code i valid,getElem?_pos b.code i bound] at eq
  rw [getElem!_pos q.code i valid,getElem!_pos b.code i bound,Option.some.inj eq]
  exact read_successors _ _

private theorem place_slots (plan scope d code) : (PlaceOperands.lower plan scope d code).1.slots = d.slots := by
  unfold PlaceOperands.lower
  split <;> rfl

private theorem resolved_width (ok : Admission.resolveBody p scope methods d = .ok b) :
    b.scope.slots.length = b.decl.slots.length := by
  unfold Admission.resolveBody at ok
  split at ok
  · repeat' first
      | cases Except.ok.inj ok; rfl
      | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
      | split at ok
  · simp only [pure_bind] at ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := Result.bind_ok ok
    obtain ⟨image,_,ok⟩ := Result.bind_ok ok
    obtain ⟨code,_,ok⟩ := Result.bind_ok ok
    cases Except.ok.inj ok
    let r := Admission.resolution p scope image
    change (ValueInputs.bodyScope r.decl).slots.length =
      (PlaceOperands.lower image.places scope r.decl code).1.slots.length
    rw [place_slots,Lifetime.scope_width]

private theorem lifetime_slots (callees quiet d code) : (LoanLiveness.elaborate callees quiet d code).1.slots = d.slots := by
  unfold LoanLiveness.elaborate
  split <;> rfl

theorem candidate_width (ok : Admission.resolveBody p scope methods d = .ok b) :
    let out := b.elaborate callees quiet
    out.input.slots.length = out.decl.slots.length := by
  have same := resolved_width ok
  by_cases h : b.decl.nativeLeaf.isSome || b.decl.isMethod
  · simp only [Admission.Body.elaborate,if_pos h]; exact same
  · simp only [Admission.Body.elaborate,if_neg h]
    rw [lifetime_slots]
    exact same

theorem frame_width {o : Admission.Origin} (ok : Admission.resolveBody o.source o.scope o.raw.methods d = .ok b)
    (frame : o.Frame q (o.candidate b)) :
    q.decl.slots.length = (o.candidate b).input.slots.length := by
  have length (s : Proc) : (Admission.beforePromising s).slots.length = s.slots.length := by
    simp [Admission.beforePromising,Proc.slots]
  have same := congrArg (fun d => d.slots.length) frame.decl
  simp only [length] at same
  exact same.trans (candidate_width ok).symm

end ViveProofs.ControlFlow
