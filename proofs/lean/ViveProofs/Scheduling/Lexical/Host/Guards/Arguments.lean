-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Guards.Shape
import ViveProofs.Scheduling.Lexical.Host.Domains
import Vive.Compiler.Package.Reference

namespace ViveProofs.Scheduling.Lexical.Host.Guards

open Vive.Core
open Vive.Compiler.Opt (ProbeArgument ProbeABI)

private theorem argument {s : Slot} (got : ProbeArgument.prepare s text i = .ok arg) :
    arg.word?.isSome = s.ty.intDomain?.isSome := by
  unfold ProbeArgument.prepare at got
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

def values (abi : ProbeABI) := abi.arguments.map ProbeArgument.word?

def types (q : CheckedProc) := (q.decl.args.filter Slot.live).map (fun a => a.ty.intDomain?.isSome)

private def collect (slots : List Slot) (xs : List String) (i : Nat) :=
  ((slots.zip xs).zipIdx i).mapM fun ((s,text),i) => ProbeArgument.prepare s text i

private theorem kinds (slots : List Slot) (sz : slots.length = xs.length) (h : collect slots xs i = .ok args) :
    mask (args.map ProbeArgument.word?) = slots.map (fun a => a.ty.intDomain?.isSome) := by
  induction slots generalizing xs i args with
  | nil => cases h; rfl
  | cons s ss ih =>
    cases xs with
    | nil => cases sz
    | cons x xs =>
      simp only [collect,List.zip_cons_cons,List.zipIdx_cons,List.mapM_cons] at h
      obtain ⟨arg,head,rest⟩ := Result.bind_ok h
      obtain ⟨args,tail,eq⟩ := Result.bind_ok rest
      cases eq
      exact List.cons.injEq _ _ _ _ |>.mpr ⟨argument head,ih (Nat.succ.inj sz) tail⟩

theorem prepared (found : p.entry root = .ok q) (h : ProbeABI.prepare p root args = .ok abi) :
    mask (values abi) = types q := by
  unfold ProbeABI.prepare at h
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

def inputs (abi : ProbeABI) := abi.arguments.map ProbeArgument.input

theorem scalars (abi : ProbeABI) : (values abi).filterMap id = Host.words (inputs abi) := by
  unfold values Host.words inputs
  induction abi.arguments with
  | nil => rfl
  | cons x xs ih => cases x; rename_i a b c d e f; cases b <;> simp_all [ProbeArgument.word?]

end ViveProofs.Scheduling.Lexical.Host.Guards
