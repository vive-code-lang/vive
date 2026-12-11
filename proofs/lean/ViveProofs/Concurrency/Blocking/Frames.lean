-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Edit
import ViveProofs.Concurrency.External.Receipt

/-! # Physical frames in the wait analysis

    The worker's incoming shape supplies the product arity needed
    to move symbolic handle names through an unpack. Registered
    declarations resolve through the same table in both interpreters. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving

variable {p : Checked}

theorem procedure (hit : p.findProc? n = some q) : p.procedure n = .ok q := by rw [Checked.procedure,hit]; rfl

theorem named (hit : p.findProc? n = some q) : p.procedure q.decl.name = .ok q := by
  have found := List.find?_some (Checked.findProc?_eq p n ▸ hit)
  have name : q.decl.name = n := eq_of_beq found
  rw [name]
  exact procedure hit

def Body (p : Checked) (a : Activation) :=
  ∃ source names mode, Hosted.Site source p names a.frame ∧ Hosted.Control p names mode ∧ a.frame.pc < a.frame.proc.code.size

theorem Body.inside (body : Body p a) : a.frame.pc < a.frame.proc.code.size := by
  obtain ⟨_,_,_,_,_,ok⟩ := body
  exact ok

theorem Body.present (body : Body p a) : p.procedure a.frame.proc.decl.name = .ok a.frame.proc := by
  obtain ⟨_,_,_,act,_⟩ := body
  obtain ⟨_,_,hit⟩ := act.known
  exact named hit

theorem Body.plain (body : Body p a) : a.frame.proc.decl.nativeLeaf.isSome = false := by
  obtain ⟨_,_,_,act,_⟩ := body
  exact act.ordinary

theorem Body.shaped (body : Body p a) (op y n) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) :
    Effects.Control.Shaped op a.frame.slots := by
  obtain ⟨_,_,_,act,_⟩ := body
  rintro _ _ _ rfl held
  exact act.unpacks site held

theorem Body.callback (body : Body p a) (call : Hosted.Request p a) : call.callee.decl.callback = none := by
  obtain ⟨_,_,_,act,control,_⟩ := body
  have leaf := control.body (act.call call.site call.found call.prepared).1
  simpa using (leaf.1 (by rw [call.native]; rfl)).2.1

theorem Body.request (body : Body p a) (raw : External.Issued p w (.active a) [] r k) :
    ∃ call : Hosted.Request p a, r = External.describe call w ∧
      k = External.resume a w call.xs call.parents call.yes call.no := by
  obtain ⟨_,_,_,act,control,_⟩ := body
  generalize eq : Task.active a = t at raw
  cases raw with
  | here site pre found leaf =>
    cases eq
    let req := Hosted.requestAt control (control.body act.known) act.typed.1
      (fun s f p => (act.call s f p).2) site pre found leaf
    exact ⟨req,rfl,rfl⟩

def Bodies (p : Checked) : Task → Prop
  | .active a => Body p a
  | .joining a _ _ l r => Bodies p l ∧ Bodies p r ∧ p.procedure a.frame.proc.decl.name = .ok a.frame.proc
  | .returned .. => True

theorem bodies (sites : Hosted.Visits src p names policy root args t) (control : Hosted.Control p names mode) : Bodies p t := by
  induction sites with
  | active h => exact ⟨_,_,_,h.site,control,h.inside⟩
  | done => trivial
  | joining h _ _ _ _ _ l r =>
    obtain ⟨_,_,hit⟩ := h.site.known
    exact ⟨l,r,named hit⟩

theorem known {c : External.Plan p name src} {bond : σ → External.Credit}
    (need : External.Needs c.method p c.root args mem (bond host))
    (trace : c.history bond driver cfg policy allow args mem host ticks u w after) : Bodies p u := by
  rcases c.record need trace with ⟨sites,_⟩ | ⟨_,_,_,_,stop⟩
  · exact bodies sites c.control
  · cases stop
    trivial

end ViveProofs.Concurrency.Blocking
