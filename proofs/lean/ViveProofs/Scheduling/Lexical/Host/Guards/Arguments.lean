-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Guards.Shape
import ViveProofs.Scheduling.Lexical.Host.Domains
import Vive.Compiler.Package.Reference

namespace ViveProofs.Scheduling.Lexical.Host.Guards

open Vive.Core
open Vive.Compiler (HostCall)

private theorem argument {s : Slot} (got : HostCall.Argument.prepare s text = .ok arg) :
    arg.word?.isSome = s.ty.intDomain?.isSome := by
  unfold HostCall.Argument.prepare at got
  cases h : s.ty.intDomain? with
  | some d =>
    rw [h] at got
    obtain ⟨_,_,eq⟩ := Result.bind_ok got
    cases eq; rfl
  | none =>
    rw [h] at got
    cases type : s.ty <;> simp [type,bind,pure,Except.bind,Except.pure] at got
    all_goals repeat' first | split at got | cases got
    all_goals rfl

def values (abi : HostCall) := abi.arguments.map HostCall.Argument.word?

def types (q : CheckedProc) := (q.decl.args.filter Slot.live).map (fun a => a.ty.intDomain?.isSome)

private def collect (slots : List Slot) (xs : List String) :=
  (slots.zip xs).mapM fun (s,text) => HostCall.Argument.prepare s text

private theorem kinds (slots : List Slot) (sz : slots.length = xs.length) (h : collect slots xs = .ok args) :
    mask (args.map HostCall.Argument.word?) = slots.map (fun a => a.ty.intDomain?.isSome) := by
  induction slots generalizing xs args with
  | nil => cases h; rfl
  | cons s ss ih =>
    cases xs with
    | nil => cases sz
    | cons x xs =>
      simp only [collect,List.zip_cons_cons,List.mapM_cons] at h
      obtain ⟨arg,head,rest⟩ := Result.bind_ok h
      obtain ⟨args,tail,eq⟩ := Result.bind_ok rest
      cases eq
      exact List.cons.injEq _ _ _ _ |>.mpr ⟨argument head,ih (Nat.succ.inj sz) tail⟩

theorem prepared (found : p.entry root = .ok q) (h : HostCall.prepare p root args = .ok abi) :
    mask (values abi) = types q := by
  unfold HostCall.prepare HostCall.prepareWith at h
  obtain ⟨q',hit,h⟩ := Result.bind_ok h
  cases Except.ok.inj (hit.symm.trans found)
  obtain ⟨os,_,h⟩ := Result.bind_ok h
  split at h <;> try cases h
  simp only [pure_bind] at h
  split at h <;> try cases h
  rename_i size
  obtain ⟨args,known,eq⟩ := Result.bind_ok h
  cases eq
  apply kinds _ (beq_iff_eq.mp size) known

def inputs (abi : HostCall) := abi.arguments.map HostCall.Argument.input

theorem scalars (abi : HostCall) : (values abi).filterMap id = Host.words (inputs abi) := by
  unfold values Host.words inputs
  induction abi.arguments with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.value <;> simp_all [HostCall.Argument.word?, HostCall.Argument.input]
    split <;> simp_all

end ViveProofs.Scheduling.Lexical.Host.Guards
