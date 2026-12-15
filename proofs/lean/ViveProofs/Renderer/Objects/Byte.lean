-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Mixed
import Vive.Core.Native.ObjectC.Machine.Object
import Vive.Core.Native.ObjectC.Machine.Rules
import Vive.Core.Difference.Reference
import ViveProofs.Renderer.Views.ByteSteps

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Machine (Block possible loadByte)
open Reference.Library.Bytes.Access (Probe)
variable {ctx : Scope} {c : Cells} {s : Slots} {m : Memory}

private theorem length (view : readByteView s src = .ok v) : readLength s src = .ok v.length := by
  obtain ⟨val,live,ok⟩ := Result.bind_ok view
  cases val <;> cases ok
  simp [readLength,live,bind,Except.bind,pure,Except.pure]

theorem within (history : Reference.History p policy q start pc s) (plan : GapPlan.Plan q)
    (gap : plan.proves (.indexed pc src idx 1)) (get : readByteView s src = .ok v)
    (at_ : readArg s idx = .ok j) : j.toNat < v.length := by
  have len := length get
  change j.toNat+1 ≤ v.length
  cases idx with
  | lit k =>
    cases at_
    simpa [GapPlan.values,GapPlan.extent,len,Except.toOption] using
      plan.gap_on_visit history.toRaw (show plan.proveGap pc (.extent src) .zero (j.toNat+1) = true from gap)
  | reg i =>
    simpa [GapPlan.values,Range.seen at_,GapPlan.extent,len,Except.toOption] using
      plan.gap_on_visit history.toRaw (show plan.proveGap pc (.extent src) (.word i) 1 = true from gap)

theorem getByte (h : ObjectC.Resident m d 1) (ok : i.toNat < (ObjectC.logical d).length) :
    loadByte d m.regions i = some (Library.Bytes.byte m (ObjectC.logical d) i.toNat) := by
  have room := h.bound
  simp only [ObjectC.logical,Nat.mul_one] at room ok
  have avail : d.start.toNat+i.toNat < m.regions[d.region]!.size := by omega
  unfold loadByte
  rw [h.region]
  change (m.regions[d.region]!).data[d.start.toNat+i.toNat]? = some m.regions[d.region]![d.start.toNat+i.toNat]!
  rw [getElem?_pos (m.regions[d.region]!).data _ avail,getElem!_pos m.regions[d.region]! _ avail]
  rfl

theorem byteReject {t : C.Views.Transfer} {cond : Option C.Scalar.Expr} (no : cond.isSome → t.failure = some n)
    (hit : possible vs s_ cond = some false) : t.failure = some n := by
  apply no
  cases cond <;> simp [possible] at *

theorem byteLength (view : C.Objects.Machine.descriptor vars c p = some d) :
    Workers.WordVal (C.Objects.Machine.lookup vars c) (.load (.outer (.field p "len"))) d.length := by
  obtain ⟨x,get,seen⟩ := Option.bind_eq_some.mp view
  cases x <;> cases seen
  obtain ⟨_,idx,got⟩ := Option.bind_eq_some.mp get
  unfold Option.join at got
  simp [Workers.WordVal,Renderer.Eval,C.Scalar.Expr.eval,C.Objects.Machine.lookup,idx,C.Objects.Machine.view,got]

theorem direct (t : C.Views.Transfer) (view : C.Objects.Machine.descriptor vars c t.view = some d)
    (idx : Workers.WordVal (C.Objects.Machine.lookup vars c) t.index x) :
    Renderer.Test (C.Objects.Machine.lookup vars c) t.toOperands.room (x.toNat < d.length.toNat) := by
  simpa only [C.Views.Transfer.Operands.room,UInt64.lt_iff_toNat_lt] using
    (Views.asWord idx).lt (Views.asWord (byteLength view))

theorem byteLoad
    (h : Match ctx base m s c) (body : ObjectC.Machine.byte bounds ctx dst src idx y n test t)
    (ran : runOp policy s m (.byteLoad dst src idx .u8) = .ok out)
    (omit_ : bounds = false → ∀ {v i}, readByteView s src = .ok v → readArg s idx = .ok i → i.toNat < v.length) :
    Follows ctx base m c (some dst) out (C.label y) (C.label n) ((Block.byte test t).eval ctx.vars c m.regions base) := by
  obtain ⟨v,old,more⟩ := Result.bind_ok ran
  obtain ⟨i,read,_⟩ := Result.bind_ok more
  obtain ⟨target,shape,place,index,yes,failure,eq⟩ := body
  obtain ⟨d,same,live,view⟩ := h.view old shape place
  have len : d.length.toNat = v.length := congrArg ByteView.length same
  have branch : possible ctx.vars c test = some (decide (i.toNat < v.length)) := by
    rw [eq,←len]
    exact Views.testedRead (direct _ view (h.arg read index)) (fun skip => len.symm ▸ omit_ skip old read)
  let x := Probe.mk policy m v i 0
  have got := Probe.load (dst := dst) x old read
  by_cases hit : i.toNat < v.length
  · have valid : x.readable := decide_eq_true hit
    rw [valid] at got
    cases Except.ok.inj (got.symm.trans ran)
    obtain ⟨dest,addr,act⟩ := Option.map_eq_some'.mp target
    have byte_ := getByte live.resident (same.symm ▸ hit)
    rw [same] at byte_
    have idx_ := ObjectC.Machine.Eval.word (base := base) (h.arg read index)
    obtain ⟨write_,assigned⟩ := h.field addr (x := x.prior) (Library.Bytes.byte_fits _)
    simp only [Probe.prior,UInt8.toNat_toUInt64,x] at write_
    refine ⟨_,?_,assigned,id,.set trivial⟩
    simp [Block.eval,C.Objects.Machine.access,branch,hit,view,idx_,←act,yes,byte_,write_,x,Probe.prior]
  · have invalid : x.readable = false := decide_eq_false hit
    rw [invalid] at got
    cases Except.ok.inj (got.symm.trans ran)
    have fail := byteReject failure (branch.trans (by simp [hit]))
    exact ⟨_,by simp [Block.eval,C.Objects.Machine.access,branch,hit,fail]; rfl,h,id,.same⟩

end ViveProofs.Renderer.Objects
