-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Interactions.Prefixes
import Vive.Compiler.Correspondence.Lexical.SmallStep.Reports

/-! A physical prefix can reach a native request before its reply.
    Use the number of preceding transitions for induction across
    returns and suspended calls. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Requests
open Reference Lexical.Owned.Exact
open Lexical.SmallStep (raisedAt)
open Lexical.SmallStep.Requested (Watcher native Pending)
open ViveProofs.Divergence (Configuration Continues Segment)

def At (g : Checked) (watch : Watcher σ) (x : Configuration σ) :=
  raisedAt (native g watch) (.next x.frame [] x.memory,x.host)

inductive Until (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (w : Watcher σ) :
    Nat → Configuration σ → Prop where
  | here (hit : At g w x) : Until g policy oracle w 0 x
  | step (move : Continues g policy oracle x y) (rest : Until g policy oracle w n y) : Until g policy oracle w (n+1) x

def Seen (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (w : Watcher σ) (x : Configuration σ) :=
  ∃ n, Until g policy o w n x

variable {o : Provider.Oracle σ} {g : Checked} {w : Watcher σ} {x y : Configuration σ}

theorem Seen.step (move : Continues g policy o x y) (h : Seen g policy o w y) : Seen g policy o w x := by
  obtain ⟨n,t⟩ := h; exact ⟨n+1,.step move t⟩

theorem Seen.before (go : Segment g policy o x y) (h : Seen g policy o w y) : Seen g policy o w x := by
  induction go with
  | nil => exact h
  | cons move _ ih => exact (ih h).step move

private theorem restore (h : Provider.Prefix g policy o q xs m a f ks n k) (obs : Seen g policy o w ⟨f,ks,n,k⟩) :
    Seen g policy o w ⟨Machine.frame q xs,[],m,a⟩ := by
  induction h with
  | begin => exact obs
  | next _ move ih => apply ih; apply Seen.step _ obs; exact move

private theorem pending (u : Until g policy o w n x) (h : Provider.Prefix g policy o q xs mem a x.frame x.stack x.memory x.host) :
    Pending g policy o w q xs mem a := by
  induction u with
  | here seen => exact ⟨_,_,_,_,h,seen⟩
  | step move _ ih => exact ih (.next h move)

theorem pending_iff : Pending g policy o w q xs m h ↔ Seen g policy o w ⟨Machine.frame q xs,[],m,h⟩ := by
  constructor
  · rintro ⟨_,_,_,_,path,hit⟩; exact restore path ⟨0,.here hit⟩
  · rintro ⟨_,h⟩; exact pending h .begin

theorem At.no_step (hit : At g w x) (move : Machine.advance g policy x.frame x.stack x.memory = .ok dest) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,site,prep,_,_,found,leaf,_⟩ := hit
  simp [Machine.advance,site,prep,found,leaf,bind,Except.bind,throw] at move

theorem Until.next (h : Until g policy o w n x) (no : ¬At g w x) :
    ∃ k y, k < n ∧ Continues g policy o x y ∧ Until g policy o w k y := by
  cases h with
  | here seen => exact (no seen).elim
  | step s t => exact ⟨_,_,Nat.lt_succ_self _,s,t⟩

theorem Until.ordinary (h : Until g policy o w n x) (move : Machine.advance g policy x.frame x.stack x.memory = .ok dest) :
    ∃ k f ks mem, k < n ∧ dest = .next f ks mem ∧ Until g policy o w k ⟨f,ks,mem,x.host⟩ := by
  obtain ⟨k,⟨f,ks,m,st⟩,lt,step,rest⟩ := h.next (fun yes => yes.no_step move)
  change Provider.Step g policy o x.frame x.stack x.memory x.host (.next f ks m) st at step
  cases step with
  | ordinary a => exact ⟨_,f,ks,m,lt,Except.ok.inj (move.symm.trans a),rest⟩
  | foreign call => exact (call.no_ordinary _ _ move).elim

theorem Until.advance (h : Until g policy o w n x)
    (move : Machine.advance g policy x.frame x.stack x.memory = .ok (.next f ks mem)) :
    ∃ k, k < n ∧ Until g policy o w k ⟨f,ks,mem,x.host⟩ := by
  obtain ⟨k,_,_,_,lt,eq,go⟩ := h.ordinary move
  cases eq; exact ⟨k,lt,go⟩

end Requests

end ViveProofs.Expressions.Resources
