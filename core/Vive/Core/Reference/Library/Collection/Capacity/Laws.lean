-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Capacity.Backing

/-! Actual capacity changes return the mathematical exit frame with
    every initialized element retained in its original position. -/
namespace Vive.Core.Reference.Library.Collection

namespace Capacity
open Adapter (Diagram)
variable {s : Style} {m : Mode} {r : Request s} {n : Scalar}

private theorem packed (r : Input) (d a : Term) (s : Style) :
    value r (s.store tuple d a)=s.store Value.record (value r d) (value r a) := by cases s <;> rfl
private theorem slot (r : Input) (v a : Term) (m : Mode) (ok : Bool) :
    interpret r (m.frame tuple v a ok)=(m.frame Value.record (value r v) (value r a) ok).toArray := by
  cases m with
  | box => cases ok <;> rfl
  | reserve _ => rfl
  | shrink fit => cases fit <;> rfl
private theorem array (r : Request s) : value r.input (store cells)=.buffer (previous r) r.source.items := by
  change Store.raw (r.input.store cells)=_; rw [load]; rfl
@[simp] theorem input (r : Request s) (m : Mode) : interpret r.input (args s m)=r.slots m r.source.cap false := by
  have v : evaluate r.input (old s)=r.source.cap.toUInt64 := by rw [←capacity r]; simp [index]
  simp only [args,params,slot,packed,array,Laws.evalBits,v,parameter]; rfl
private theorem shape (s : Style) (v : Value) (h : s.packed → a=b) : s.store Value.record v a=s.store Value.record v b := by
  cases s <;> first | rfl | rw [h rfl]
theorem output (h : asks r m n) :
    interpret r.input (params s m (Issue.mark [] (demand s m n)) n true)=r.slots m (next r m) true := by
  have owner : value r.input (Issue.mark [] (demand s m n)) = Value.buffer (destination_ r m) r.source.items :=
    storage h _
  have pack : s.packed → Value.word (evaluate r.input n) = .word (next r m).toUInt64 := by
    intro p; rw [←h.2.2 p]; simp [index]
  simp only [params,slot,packed,owner,Laws.evalBits,parameter,shape s _ pack]; rfl
theorem keep (h : m≠Mode.box) : r.slots m r.source.cap false=r.slots m r.source.cap true := by
  cases m with
  | box => contradiction
  | reserve _ => rfl
  | shrink fit => cases fit <;> rfl

private def fire (s : Style) (m : Mode) (v : Route Scalar) := Contract.mk (args s m) (stage s m v)
theorem issue (h : asks r m n) : (fire s m (.ask n)).spec r.input=spec s m r := by
  let d := demand s m n
  let res := Reference.request r.policy r.mem (charge r (next r m))
  have b : next r m≤s.limit := h.2.1
  have decision : Question.test r.input (.admit [] d)=res.1 := congrArg Prod.fst (request h)
  have cost : d.ask r.input r.mem=res := request h
  unfold d res at decision cost
  simp only [spec,result,b,↓reduceIte,fire,stage,Contract.spec,Contract.answer,Diagram.eval,decision,acquire]
  cases (Reference.request r.policy r.mem (charge r (next r m))).1 <;>
    simp [success,Diagram.eval,output h,Request.call,Demand.paid,Action.apply,release h,cost]
theorem execute (r : Request s) (m : Mode) (v : Route Scalar) (h : agrees r m (Choose.into r.input v)) :
    (fire s m v).spec r.input=spec s m r := by
  cases v with
  | invalid =>
    change ¬next r m ≤ s.limit at h
    simp [fire,stage,Construction.reject,spec,result,h,Request.call,retained]
  | keep =>
    obtain ⟨same,ok⟩ := h
    simp [fire,stage,success,Contract.spec,Contract.answer,Diagram.eval,spec,result,same,r.valid.2,Request.call,retained,keep (r:=r) ok]
  | ask n => exact issue h

theorem exact (s : Style) (m : Mode) (pre : s.packed → m≠.box) (r : Request s) :
    (resize s m).spec r.input = spec s m r := by
  have h := execute r m _ (selected r m pre)
  simpa only [resize,fire,Contract.spec,Contract.answer,Diagram.eval_bind] using h
end Capacity

end Vive.Core.Reference.Library.Collection
