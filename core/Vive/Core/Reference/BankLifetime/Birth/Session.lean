-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Birth.Select

namespace Vive.Core.Reference.BankLifetime
namespace Birth

open Scheduler (World Task Activation)
open Interleaving.Hosted (run Driver Respondent)
open Interleaving.Runnable (boot)
open Linked.Typed (Available)
open Linked (Continuous)
open FrameOccupancy.Composition (Inputs)
variable {p : Checked} {q : CheckedProc} {driver : Driver σ} {args : Slots}

def Supports (p : Checked) (q : CheckedProc) := q.decl.args.length ≤ 2^63 ∧ Covers p
instance (p q) : Decidable (Supports p q) := by unfold Supports; infer_instance

private theorem Covers.replies (h : Covers p) : Respondent p names driver := by
  intro name _ q site leaf
  have local_ := (h.body site).1
  cases native : q.decl.nativeLeaf <;> simp_all

structure Session (p : Checked) (driver : Driver σ) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (admit : Nat → Activation → Bool) (t : Task) (w : World) (host : σ) : Prop where
  plan : Covers p
  control : Tree p 0 t
  valid : (tracked p t).Valid w.nextBank
  checked : Available p driver cfg policy admit t w host

private theorem start (supported : Supports p q) (found : p.findProc? name = some q)
    (input : Inputs p.records q.decl args)
    (typed : Available p driver cfg policy admit (boot q args m).1 (boot q args m).2 host) :
    Session p driver cfg policy admit (boot q args m).1 (boot q args m).2 host := by
  have arity := input.arity
  have body := supported.2.body found
  refine ⟨supported.2,.live ⟨body,?_,body.2.2.1,.root (Nat.zero_le _)⟩,?_,typed⟩
  · simp [boot,Scheduler.boot,Scheduler.privateBanks,System.initial,Machine.frame,Proc.slots,arity]
  · apply Table.Flow.pad.valid
    exact initial body input (arity ▸ supported.1)

theorem ordinary (scope : Interleaving.Hosted.Certificate src p name) (supported : Supports p scope.proc)
    (typed : Inputs p.records scope.proc.decl args) :
    Session p driver cfg policy admit (boot scope.proc args m).1 (boot scope.proc args m).2 host :=
  start supported scope.resolved typed (Available.ordinary scope typed supported.2.replies)

theorem unwind (scope : Interleaving.Hosted.Unwind src p name) (supported : Supports p scope.proc)
    (typed : Inputs p.records scope.proc.decl args) :
    Session p driver cfg policy admit (boot scope.proc args m).1 (boot scope.proc args m).2 host :=
  start supported scope.resolved typed (Available.unwind scope typed supported.2.replies)

theorem Session.schedule (h : Session p driver cfg policy admit t w host)
    (ran : run driver p cfg policy t (w,host) ticks admit = .ok (u,z,next)) :
    Session p driver cfg policy admit u z next ∧ Path p t w u z := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact ⟨h,.same _ _⟩
  | cons tick rest ih =>
    obtain ⟨⟨mid,v,h₁⟩,step,done⟩ := Result.bind_ok ran
    have checked : Available p driver cfg policy admit mid v h₁ := Linked.Typed.after h.checked step
    obtain ⟨control,flow⟩ := h.control.step h.plan step (h.checked (ticks := []) rfl) (checked (ticks := []) rfl)
    obtain ⟨session,tail⟩ := ih ⟨h.plan,control,flow.valid h.valid,checked⟩ done
    exact ⟨session,flow.trans tail⟩

/-- At every cut between two successful observations the same physical
    locator names the same word-array owner. This includes inputs with
    epoch zero and direct owners recovered from collection storage. -/
theorem Session.through (h : Session p driver cfg policy admit t w host)
    (first : (positions t).Holds key realm token xs)
    (before : run driver p cfg policy t (w,host) ticks admit = .ok (mid,m,middle))
    (later : run driver p cfg policy mid (m,middle) tail admit = .ok (u,z,next))
    (last : (positions u).Holds key realm other ys) :
    Continuous (positions mid) key realm token other xs ys := by
  obtain ⟨now,part⟩ := h.schedule before
  obtain ⟨vs,cells,id,extent⟩ := Table.Flow.through h.valid part (now.schedule later).2
    ((agrees p t _ _ _ _).mpr first) ((agrees p u _ _ _ _).mpr last)
  exact ⟨vs,(agrees p mid _ _ _ _).mp cells,id,extent⟩

theorem Session.expired (h : Session p driver cfg policy admit t w host)
    (first : (positions t).Holds key realm token xs)
    (before : run driver p cfg policy t (w,host) ticks admit = .ok (mid,m,middle))
    (gone : ∀ vs, ¬(positions mid).Holds key realm token vs)
    (later : run driver p cfg policy mid (m,middle) tail admit = .ok (u,z,next)) :
    ¬(positions u).Holds key realm other ys := by
  intro last
  obtain ⟨vs,seen,_⟩ := h.through first before later last
  exact gone vs seen

end Birth

end Vive.Core.Reference.BankLifetime
