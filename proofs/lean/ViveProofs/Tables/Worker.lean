-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tables.Lookup
import ViveProofs.Renderer.Workers
import ViveProofs.Renderer.Workers.Parameters

/-! Exact table lookups in the emitted C worker. Its one mutable word
    object carries the input key and the resulting word on both exits. -/
namespace ViveProofs.Tables
open Vive.Core Native Reference
open Vive.C.Scalar
open Vive.Compiler.Correspondence.Tables
open Renderer.Workers

private theorem one {q : CheckedProc} (h : signature q) :
    ∃ slot, q.decl.args = [slot] ∧ slot.ty = .word := by
  have info := h.2
  cases hs : q.decl.args with
  | nil => simp [hs] at info
  | cons a rest =>
    simp [hs] at info
    exact ⟨a,by simp [info.2],info.1.1⟩

private theorem parameter {q : CheckedProc} (h : signature q) (layout : ScalarC.Workers.Signature q w) :
    ∃ v, w.params = [v] ∧ v.ty = .u64 := by
  obtain ⟨slot,slots,ty⟩ := one h
  have has : w.params.map (some ·.ty) = [some CType.u64] := by
    rw [←layout.1,slots]
    simp only [List.map_cons,List.map_nil,ty]
    rfl
  cases ps : w.params with
  | nil => simp [ps] at has
  | cons v vs =>
    simp [ps] at has
    exact ⟨v,by simp [has.2],has.1⟩

private theorem initial (h : signature q) (i : UInt64) : Initialized q (entrySlots q (argument i)) := by
  obtain ⟨a,slots,ty⟩ := one h
  have empty := List.isEmpty_iff.mp h.1
  intro j v hit _
  cases j with
  | zero => exact ⟨.word i,by simp [entrySlots,argument]⟩
  | succ j => simp [Proc.slots,slots,empty] at hit

private theorem inputs {w : Worker} (param : w.params = [v]) (ty : v.ty = .u64) (i : UInt64) :
    Arguments w (argument i) [i.toNat] := by
  refine ⟨by simp [param,argument],?_⟩
  intro j a b found held
  cases j with
  | succ j => simp [param] at found
  | zero =>
    simp [param] at found
    cases found
    cases held
    rw [ty]
    exact ⟨i.toNat,rfl,Renderer.word_range i,payload_word i⟩

/-- With the renderer's private object layout, the complete C worker
    returns the exact lexical value or refuses with the original key.
    Slot zero is the in-place word parameter. -/
def Reads (issued : ScalarC.Verified graph l name) (d : Vive.Source.Declaration) (key : UInt64) (extra : Nat) : Prop :=
    let text := issued.image.definition.text
    let worker := issued.image.definition.worker
    l.render = .ok issued.unit ∧ text ∈ issued.unit.definitions ∧
      ∃ v dest, value d key = .ok v ∧
        runWorker text worker.address (extra+2) (worker.storage [key.toNat]) = .returned v.isSome dest ∧
        dest 0 = some ⟨.u64,some (v.getD key).toNat,true⟩

theorem rendered (issued : ScalarC.Verified graph l name)
    (table : Vive.Compiler.Correspondence.Tables.Certificate d issued.image.proc) (key : UInt64) (extra : Nat) :
    Reads issued d key extra := by
  let w := issued.image.definition.worker
  have sig := issued.image.certificate.signature
  obtain ⟨p,params,ty⟩ := parameter table.frame sig
  have arg : w.params[0]? = some p := by simp [w,params]
  have idx := indexed issued.image
  have vacant : VacantLocals issued.image.proc issued.image.proc.decl.locals.length := by
    simp [VacantLocals,List.isEmpty_iff.mp table.frame.1]
  have aligned := Aligned.enter sig vacant idx (inputs params ty key)
  obtain ⟨render,member,agrees⟩ := issued_agreement (m := {}) (policy := {}) issued
    idx.distinct (initial table.frame key) aligned (extra+2)
  let found := table.lookup.table.words[key.toNat]?
  have read : value d key = .ok found := table.read key
  rw [table.exec,read] at agrees
  refine ⟨render,member,found,?_⟩
  cases status : runWorker issued.image.definition.text w.address (extra+2) (w.storage [key.toNat]) with
  | undefined | running _ =>
    rw [status] at agrees
    contradiction
  | returned flag store =>
    rw [status] at agrees
    obtain ⟨slots,result,held⟩ := agrees
    change Except.ok (outcome key found,_) = _ at result
    cases result
    obtain ⟨word,slot,stored⟩ := held.word (param_binding arg) ty ⟨.word (found.getD key),rfl⟩
    have same : word = found.getD key := Except.ok.inj slot.symm
    rw [same,idx.parameter arg] at stored
    exact ⟨store,read,rfl,stored⟩

end ViveProofs.Tables
