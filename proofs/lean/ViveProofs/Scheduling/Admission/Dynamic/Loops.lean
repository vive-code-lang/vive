-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Endless

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}

theorem Endless.live {x : Task × World × σ} (h : Endless d p cfg policy x b) : phase x.1 = .live := by
  obtain ⟨_,_,rfl,_,ok⟩ := h
  exact (ok 0).1

private theorem active_before (go : take d p cfg policy i s t bits = .ok (u,z)) (live : phase u = .live) : phase t = .live := by
  cases t <;> try rfl
  cases go
  exact live

theorem Endless.cons (go : take d p cfg policy i s t bits = .ok (u,z))
    (h : Endless d p cfg policy (u,z) (bits.next (asked i t))) : Endless d p cfg policy (t,s) bits := by
  have live := active_before go h.live
  obtain ⟨states,choices,first_,vote,ok⟩ := h
  let path : Trace σ := Nat.rec (t,s) (fun j _ => states j)
  let stream : Nat → Bits := Nat.rec bits (fun j _ => choices j)
  refine ⟨path,stream,rfl,rfl,?_⟩
  intro j
  cases j with
  | zero => exact ⟨live,i,go.trans (congrArg Except.ok first_.symm),vote⟩
  | succ k => exact ok k

theorem Script.endless (past : Script d p cfg policy t s bits ts u z r)
    (future : Endless d p cfg policy (u,z) r) : Endless d p cfg policy (t,s) bits := by
  induction past with
  | nil => exact future
  | cons one _ ih => exact Endless.cons one (ih future)

/-- A repeatable live turn with no change in state and no
    consumed grant supplies an actual infinite execution. -/
theorem Session.Seen.loop {e : Session σ} (seen_ : e.Seen t s) (live : phase t = .live)
    (same : e.step i s t bits = .ok (t,s)) (off : asked i t = false) : ∃ b, e.endless b := by
  obtain ⟨_,_,go⟩ := seen_
  obtain ⟨b,run⟩ := scripted go bits
  exact ⟨b,run.endless ⟨fun _ => (t,s),fun _ => bits,rfl,rfl,fun _ => ⟨live,i,same,by simp [Bits.next,off]⟩⟩⟩

end ViveProofs.Scheduling.Admission.Dynamic
