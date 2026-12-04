-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Service
import Vive.Core.Native.ScalarC.Hosted.Adapter
import Vive.Core.Reference.SlotTransfer

/-! Pair the source's provider step with a C effect on any private
frame representation. Both issue the same ordered word arguments
and resume on the same response and host state. -/
namespace ViveProofs.Renderer.Hosted
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar.Foreign (BlockEffect Host Reply)
open ScalarC.Hosted
variable {α σ : Type} {registry : Catalog} {service : Host σ} {p : Checked} {q : CheckedProc}
variable {policy : RunPolicy} {parents : List Continuation} {m : Memory} {s : Slots} {st final : σ}
variable {op : BlockEffect α} {rel : Next → α → Prop}

structure Matched (source : Next → σ → Prop) (target : α → σ → Prop)
    (rel : Next → α → Prop) : Prop where
  forward : ∀ {next final}, source next final → ∃ out, target out final ∧ rel next out
  reverse : ∀ {out final}, target out final → ∃ next, source next final ∧ rel next out

abbrev Src (p : Checked) (policy : RunPolicy) (registry : Catalog) (service : Host σ)
    (f : Frame) (stack : List Machine.Continuation) (m : Memory) (st : σ) :=
  Provider.Step p policy (oracle registry service) f stack m st

abbrev requestedArgs (a : Adapter reg p texts name sym) (s : Slots) (args : List Nat) :=
  arguments (ports a.proc.decl) (SlotTransfer.actuals s args)

def answered (a : Adapter reg p texts name sym) (q : CheckedProc) (yes no : Nat) (s : Slots) (args : List Nat) (r : Reply) : Frame :=
  ⟨q,if r.ok then yes else no,SlotTransfer.restored s args (produce (ports a.proc.decl) (SlotTransfer.actuals s args) r)⟩

theorem adapter_step_iff (a : Adapter registry p texts name sym)
    (site : q.code[pc]? = some (.step (.call name types args []) yes no)) :
    Src p policy registry service ⟨q,pc,s⟩ parents m st next final ↔
      ∃ r, service a.handler.symbol (requestedArgs a s args) st r final ∧ next = .next (answered a q yes no s args r) parents m := by
  have find_ : findProc p name = .ok a.proc := by rw [findProc,a.selected]
  constructor
  · intro src
    cases src with
    | ordinary raw =>
      simp [advance,site,SlotTransfer.prepare,find_,a.external,bind,Except.bind,throw] at raw
    | foreign call =>
      cases call with
      | dispatch hit pre source leaf got =>
        cases Option.some.inj (site.symm.trans hit)
        cases Except.ok.inj (find_.symm.trans source)
        cases Option.some.inj (a.external.symm.trans leaf)
        rw [SlotTransfer.prepare] at pre
        cases pre
        obtain ⟨ps,reply,profile,given,rfl⟩ := got
        cases Option.some.inj (a.registered.symm.trans profile)
        exact ⟨reply,given,rfl⟩
  · rintro ⟨r,given,rfl⟩
    exact .foreign (.dispatch (out := ⟨r.ok,produce (ports a.proc.decl) (SlotTransfer.actuals s args) r,m⟩)
      (parents := []) site SlotTransfer.prepare find_ a.external ⟨_,r,a.registered,given,rfl⟩)

theorem pure_match {A R : Type} {host : Host σ A R} {op : BlockEffect α A R} {logic : Provider.Oracle σ}
    (run : advance p policy frame_ parents m = .ok next) (act : op = .pure dst) (same : rel next dst) :
    Matched (Provider.Step p policy logic frame_ parents m st) (Vive.C.Scalar.Foreign.Step host op st) rel := by
  constructor
  · intro next' final src
    cases src with
    | ordinary fired =>
      cases Except.ok.inj (fired.symm.trans run)
      exact ⟨_,.pure act,same⟩
    | foreign h => exact (h.no_ordinary policy _ run).elim
  · intro out final observed
    rw [act] at observed
    cases observed with
    | query req _ => cases req
    | pure ran =>
      cases BlockEffect.pure.inj ran
      exact ⟨_,.ordinary run,same⟩

theorem ordinary_match (run : advance p policy frame_ parents m = .ok next) (act : op = .pure dst) (same : rel next dst) :
    Matched (Src p policy registry service frame_ parents m st) (Vive.C.Scalar.Foreign.Step service op st) rel :=
  pure_match run act same

theorem query_match (a : Adapter registry p texts name sym) (sup : Supplies registry service)
    (site : q.code[pc]? = some (.step (.call name types args []) yes no))
    (offer : op = .query ⟨a.handler.symbol,requestedArgs a s args,resume_⟩)
    (got : ∀ r, Writes (ports a.proc.decl) r → rel (.next (answered a q yes no s args r) parents m) (resume_ r)) :
    Matched (Src p policy registry service ⟨q,pc,s⟩ parents m st) (Vive.C.Scalar.Foreign.Step service op st) rel := by
  have writes {r final} (given : service a.handler.symbol (requestedArgs a s args) st r final) : Writes (ports a.proc.decl) r :=
    sup _ _ _ _ _ _ a.registered given
  constructor
  · intro next final src
    obtain ⟨r,called,rfl⟩ := (adapter_step_iff a site).mp src
    exact ⟨_,.query offer called,got r (writes called)⟩
  · intro out final observed
    rw [offer] at observed
    cases observed with
    | pure bad => cases bad
    | query req called =>
      cases BlockEffect.query.inj req
      exact ⟨_,(adapter_step_iff a site).mpr ⟨_,called,rfl⟩,got _ (writes called)⟩

end ViveProofs.Renderer.Hosted
