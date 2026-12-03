-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Reads
import ViveProofs.Concurrency.Interference.Full.Visit

/-! A local instruction can change its frame, saved continuations
    and private bank rows. Its next task is independent of the
    world, including the allocation table and protocol state. -/
namespace ViveProofs.Concurrency.Interference.Full
open Vive.Core Reference
open Scheduler (Task Activation World)
open Confluence (thread)

def Free (h : Handler σ) (a : Activation) :=
  ∀ {w u z}, h a w = .ok (u,z) → ∀ v, h a v = .ok (u,v)

theorem Commutes.symm (ok : Commutes f a b m) : Commutes f b a m := by
  intro _ _ _ _ left right
  obtain ⟨w,r,l⟩ := ok right left
  exact ⟨w,l,r⟩

theorem Free.commutes (quiet : Free f a) : Commutes f a b m := by
  intro _ _ _ _ left right
  cases left.symm.trans (quiet left m)
  exact ⟨_,right,quiet left _⟩

def direct : Instr → Bool
  | .jump .. | .ret .. => true
  | .step op .. => Confluence.plain op
  | .fault => false

def localOnly : Instr → Bool
  | .step .choice .. => true
  | ins => direct ins

private theorem permitted (ok : direct i) : Confluence.basic i ∧ frameOnly i := by
  cases i <;> first | contradiction | exact ⟨rfl,rfl⟩ | skip
  case step op _ _ => cases op <;> first | contradiction | exact ⟨rfl,rfl⟩

private theorem op {a : Activation} (ok : direct ins) (pc : a.frame.proc.code[a.frame.pc]? = some ins) :
    Free (Scheduler.active p cfg policy) a := by
  intro w u z ran other
  obtain ⟨h,plain⟩ := permitted ok
  have sel := Interleaving.hit pc
  obtain ⟨eq,free⟩ := normal (p := p) (cfg := cfg) (policy := policy) (w := w) pc (feasible h)
  rw [eq] at ran
  rw [(normal pc (feasible h)).1]
  obtain ⟨n,move,_⟩ := Confluence.framed (by rw [sel]; exact free) ran
  have none_ : (thread a).write = none := (localWrites (a := thread a) (by simpa [accepts,thread,pc] using plain)).2
  have fixed (m) : Machine.advance p policy a.frame a.stack m = .ok (Confluence.replace m n) := by
    have next := Confluence.lifted (by rw [pc]; exact h) move m
    change Machine.advance _ _ _ _ _ = .ok (Confluence.replace (Confluence.apply m (thread a).write) n) at next
    rw [none_] at next
    exact next
  simp only [Scheduler.advanceFrame,sel,free,fixed] at ran ⊢
  cases n <;> simp only [Confluence.replace,bind,Except.bind,pure,Except.pure] at ran ⊢
  · cases ran; rfl
  · cases ins with
    | fault => contradiction
    | jump => cases ran; rfl
    | step op _ _ => cases op <;> first | contradiction | (cases ran; rfl)
    | ret =>
      cases back : a.saved <;> simp only [back] at ran ⊢
      · contradiction
      rename_i h ks
      cases ret : Scheduler.rejoin h.cut a.held h.held <;> simp only [ret] at ran ⊢
      · contradiction
      cases ran; rfl

theorem free {a : Activation} (ok : accepts (thread a) (fun _ => localOnly)) : Free (Scheduler.active p cfg policy) a := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [accepts,thread,pc,Option.any] at ok
  · contradiction
  unfold localOnly at ok
  split at ok
  · intro w u z ran other
    simp only [Scheduler.active,Interleaving.hit pc] at ran ⊢
    cases ran
    rfl
  · exact op ok pc

end ViveProofs.Concurrency.Interference.Full
