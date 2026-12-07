-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Workers.Storage

/-! Exact word transport between Reference slots and C objects. -/

namespace ViveProofs.Renderer.Workers
open Vive.Core Native Reference
open Vive.C.Scalar
open ScalarC.Workers (binding)
variable {w : Worker} {addr : Address} {store : Store} {slots : Slots} {v : Variable} {i : Nat}

theorem payload_word (n : UInt64) : Payload .u64 (.word n) n.toNat := by
  simp [Payload,raw,intWord_nat]

theorem word_cast (x : UInt64) : CType.u64.convert x.toNat = x.toNat := convert_id (word_range x)

theorem decoded (n : Int) (fit : CType.u64.Fits n) : (intWord n).toNat = n :=
  (u64_convert n).symm.trans (convert_id fit)

theorem Aligned.word (live : Aligned w addr store slots)
    (var : binding w i = some v) (typed : v.ty = .u64) (present : ∃ value,slots[i]? = some (some value)) :
    ∃ n : UInt64, readArg slots (.reg i) = .ok n ∧ store (addr v.place) = some ⟨.u64,some n.toNat,true⟩ := by
  obtain ⟨u,seen⟩ := present
  obtain ⟨n,found,fit,_,ok⟩ := live.read var seen
  rw [typed] at found fit ok
  have value := ok (by decide)
  refine ⟨intWord n,?_,?_⟩
  · simp [readArg,liveAt,seen,value,bind,Except.bind,pure,Except.pure]
  · rw [decoded n fit]
    exact found

theorem read_present (h : readArg slots (.reg i) = .ok u) : ∃ v, slots[i]? = some (some v) := by
  obtain ⟨v,seen,_⟩ := Result.bind_ok h
  exact ⟨v,live_cell seen⟩

abbrev WordVal (get : Lookup) (x : Expr) (n : UInt64) : Prop := Eval get x .u64 n.toNat

theorem Aligned.load (live : Aligned w addr store slots)
    (var : binding w i = some v) (typed : v.ty = .u64) (read : readArg slots (.reg i) = .ok n) :
    WordVal ((State.mk store locals).lookup addr) (.load (.outer v.place)) n := by
  obtain ⟨k,same,cell⟩ := live.word var typed (read_present read)
  cases Except.ok.inj (same.symm.trans read)
  simp [WordVal,Eval,Expr.eval,State.lookup,cell]

theorem Aligned.assignWord {temps : Store} {x : Expr} {value : UInt64} (live : Aligned w addr store slots) (var : binding w i = some dst) (ty : dst.ty = .u64)
    (expr : WordVal ((State.mk store temps).lookup addr) x value) :
    (Action.assign (.outer dst.place) x).exec addr k ⟨store,temps⟩ = k ⟨writeVar store addr dst value.toNat,temps⟩ := by
  obtain ⟨_,cell⟩ := live.allocated var
  unfold WordVal Eval at expr
  simp [Action.exec,expr,State.write,State.lookup,cell,writeVar,ty,word_cast,guard]

theorem assign_convert (ready : store (addr v.place) = some ⟨v.ty,old,true⟩)
    (h : Eval ((State.mk store locals).lookup addr) x t n) :
    (Action.assign (.outer v.place) x).exec addr (exitTo label) ⟨store,locals⟩ =
      some ⟨label,writeVar store addr v (v.ty.convert n)⟩ := by
  unfold Eval at h
  rw [Action.exec,h]
  simp [State.write,State.lookup,ready,writeVar,guard,exitTo]

theorem assign_var (ready : store (addr v.place) = some ⟨v.ty,old,true⟩)
    (h : Eval ((State.mk store locals).lookup addr) x t n) (fit : v.ty.Fits n) :
    (Action.assign (.outer v.place) x).exec addr (exitTo label) ⟨store,locals⟩ =
      some ⟨label,writeVar store addr v n⟩ := by
  simpa only [convert_id fit] using assign_convert ready h

end ViveProofs.Renderer.Workers
