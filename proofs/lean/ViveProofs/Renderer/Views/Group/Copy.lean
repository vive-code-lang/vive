-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ViveProofs.Renderer.Views.Group.Separation
import ViveProofs.Renderer.Views.Copy.Result

/-! The selected slot layout and the recorded occupancy bits
    supply every C operand read by the guarded copy. Its residual
    path gives a passage to the matching publication state. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open FrameOccupancy.Composition (Shaped)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)

include typed cur in
theorem fromMask (x : occupiedSlot f pc k tag) : ∃ v, s[k]? = some (some v) ∧ Shaped p.records tag v := by
  let g := Core.Typing.env p f.proc.decl notes.plan
  let frame := (Typed.context notes f.proc pc).frame
  have real := cur.typed.physical
  have recorded := (Typed.site typed cur.typed.position.reached).2.1
  have width : frame.size = f.proc.decl.slots.length := by simpa [frame,Core.Typing.env] using real.width
  have small : k < frame.size := width.symm ▸ x.1
  have idx : (frame[k]!,k) ∈ frame.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simp [small,getElem!_pos frame k small])
  have mark := (recorded.2.2.2.2 _ idx).2.1
  have live : Core.Typing.occupied frame[k]! := mark.symm.trans x.2.1
  obtain ⟨v,val,kind⟩ := (real.slot k).get live
  have fits : k < s.size := real.size.symm ▸ small
  refine ⟨v,by rw [Array.getElem?_eq_getElem fits,←getElem!_pos s k fits,val],?_⟩
  simpa only [Core.Typing.env,Core.Typing.Env.ty,Core.Typing.Env.slot,List.getElem?_toArray,x.2.2] using kind

include typed cur in
theorem presentWord (x : occupiedSlot f pc k .word) (slot : C.Views.word? f.worker.vars dst = some k) : ∃ b, C.Views.readWord cs k = some b := by
  obtain ⟨_,val,kind⟩ := fromMask typed cur x
  cases kind with
  | @word x => exact ⟨x,by simp [C.Views.readWord,cur.storage.atWord val (.inr (C.Views.named_word slot))]⟩

include typed cur in
theorem presentView (x : occupiedSlot f pc k .bytes) :
    ∃ d v, C.Views.readView cs k = some d ∧ s[k]! = some (.byteView v) ∧ Encodes d v ∧ Backed m v := by
  obtain ⟨_,val,kind⟩ := fromMask typed cur x
  cases kind
  obtain ⟨_,get,holds⟩ := cur.storage.paired val (by intro _ eq; cases eq)
  cases holds with
  | view enc live => exact ⟨_,_,by simp [C.Views.readView,get],by simp [CallInventory.value_eq_join,val],enc,live⟩

open C.Views.Copy (Plan Job)
open C.Views.Program (advance ordinary openCopy resolve)

private def takes (p : Plan) (x y : UInt64) (job : Job) :=
  p.minimum ≤ job.count ∧ x = 0 ∧ y = 0 ∧ job.count = job.input.len ∧ job.count ≤ job.output.len
private instance {p : Plan} : Decidable (takes p x y j) := by unfold takes; infer_instance

private theorem accepts {p : Plan} {job : Job} {s : C.Views.Slots} (c : C.Views.Copy.Check find w p)
    (cur : ByteCopy.Inputs w s job) (rd : C.Views.readWord s (w.params.length+3) = some x)
    (wr : C.Views.readWord s (w.params.length+4) = some y) :
    p.open? w.vars s = some (if takes p x y job then some job else none) := by
  simp only [Plan.open?,C.Views.Copy.word,c.layout.size,c.layout.read,c.layout.written,Option.some_bind,
    C.Views.getView,c.layout.input,c.layout.output,cur.source,cur.target,cur.count,rd,wr,Option.bind_eq_bind]
  cases job
  simp only [takes,← UInt64.not_lt]
  repeat' first | (split <;> simp_all [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]) | omega

include typed cur in
theorem copying (stack : Stack im notes policy scope m f start ks ls)
    (site : f.proc.code[pc]? = some (.step (.cmp .lt (.reg i) (.reg k)) y n)) (fetch : f.worker.fetch loc = some (.copying p_)) (ok : CopyCheck f p_ i k) :
    Adjustment (resolve unit.definitions) im.definition.worker.params.length
      (ordinary (resolve unit.definitions) f.worker ⟨p_.fallback,cs,m.regions⟩ ls)
      (openCopy (resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable p_) := by
  have inputs := ok.supplies pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp site).1) (by simp [copySite,site])
  obtain ⟨d,u,src,su,enc,has⟩ := presentView typed cur inputs.1
  obtain ⟨e,v,dst,sv,rep,live⟩ := presentView typed cur inputs.2.1
  obtain ⟨count,size⟩ := presentWord typed cur inputs.2.2.1 ok.route.layout.size
  obtain ⟨r,rd⟩ := presentWord typed cur inputs.2.2.2.1 ok.route.layout.read
  obtain ⟨w,wr⟩ := presentWord typed cur inputs.2.2.2.2 ok.route.layout.written
  let c := ok.route
  let job : Job := ⟨d,e,count⟩
  have columns : ByteCopy.Inputs f.worker cs job :=
    ⟨src,dst,size,by rw [cur.storage.size]; exact c.layout.space⟩
  rw [openCopy,accepts c columns rd wr]
  by_cases h : takes p_ r w job
  · rw [if_pos h]
    obtain ⟨_,rfl,rfl,len,space⟩ := h
    have mem : ByteCopy.Holds job m.regions :=
      ⟨ByteCopy.lives enc has (UInt64.le_of_eq len),ByteCopy.lives rep live space⟩
    have sep := disjoint job enc rep (UInt64.le_of_eq len) space (pairAt cur stack fetch _ _ su sv)
    obtain ⟨out,visible,finish,pass,equal⟩ := ByteCopy.replay (loc:=loc) (ks:=ls) c columns rd wr mem sep
    have block : f.worker.fetch p_.fallback = some (c.route.row p_ 0) := by rw [c.path.1]; exact ByteCopy.row c 0 (by decide)
    have trail := pass.rest
    rw [advance,block] at trail
    simp only [finish]
    exact .deliver trail (stack.delivers equal)
  · rw [if_neg h]
    exact .standard .same

end ViveProofs.Renderer.Views.Group
