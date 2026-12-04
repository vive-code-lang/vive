-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Replies

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep (Exclusive Converges Diverges Blocks)
open Lexical.SmallStep.Intent (seeks)

/-- A deterministic poller chooses one eventual reply. -/
theorem exclusive (poll : Poller σ) : Exclusive (channel (settled poll)) where
  call := by
    intro f args m v s w t a b
    have env := ViveProofs.Expressions.Progress.fixed (oracle := settled poll) (deterministic poll) true none
    obtain ⟨v,z⟩ := env.call (f := f) (args := args) (m := (m.1,m.2.2)) (s := (s.1,s.2.2)) (t := (t.1,t.2.2))
      ⟨rfl,a.1⟩ ⟨rfl,b.1⟩
    obtain ⟨first_,second⟩ := Prod.mk.inj z
    exact ⟨v,Prod.ext first_ (Prod.ext (a.2.trans b.2.symm) second)⟩
  choose := fun a b => ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

private theorem continued {send : Lexical.SmallStep.Dispatch ι ω} (det : Lexical.SmallStep.Functional send)
    (path : Lexical.SmallStep.Path send a s b t) (out : Lexical.SmallStep.Finite send a s v z) :
    Lexical.SmallStep.Live send b t := by
  induction path with
  | refl =>
    cases out with
    | refl => exact .inl ⟨_,rfl⟩
    | cons one _ => exact .inr ⟨_,_,one⟩
  | cons one rest ih =>
    cases out with
    | refl => cases one
    | cons first_ tail =>
      obtain ⟨rfl,rfl⟩ := Lexical.SmallStep.Tick.unique det one first_
      exact ih tail

theorem alternative {x : Store σ} {poll : Poller σ} :
    ¬Converges (source src pol (settled poll)) name xs x ↔
      Diverges (source src pol (settled poll)) name xs x ∨ Blocks (source src pol (settled poll)) name xs x := by
  rw [Lexical.SmallStep.divergence_iff (exclusive poll)]
  constructor
  · intro no
    by_cases blocked : Blocks (source src pol (settled poll)) name xs x
    · exact .inr blocked
    · exact .inl ⟨no,blocked⟩
  · rintro (⟨no,_⟩|stopped)
    · exact no
    rintro ⟨v,z,read⟩
    have ran := Lexical.SmallStep.returns_iff.mpr read
    obtain ⟨_,_,path,no⟩ := stopped
    exact no (continued (Lexical.SmallStep.fixed (exclusive poll)) path ran)

def waiting (poll : Poller σ) : Watch σ :=
  ⟨fun _ => False,fun leaf args x => Spins (poll leaf args x.1) x.2.2⟩

def NoErrors (poll : Poller σ) := ∀ name args m h, (poll name args m h).isOk

theorem no_error (h : Reports f s msg) : ∃ t, f t = .error msg := by
  induction h with
  | error hit => exact ⟨_,hit⟩
  | wait _ _ ih => exact ih

theorem delayed_waiting (law : NoErrors poll) : delayed poll = waiting poll := by
  unfold delayed waiting
  congr 1
  funext name args x
  apply propext
  constructor
  · rintro (⟨msg,err⟩|spin)
    · obtain ⟨s,bad⟩ := no_error err
      have hi := law name args x.1 s
      rw [bad] at hi
      cases hi
    · exact spin
  · exact Or.inr

/-- Nontermination in the atomic lexical model, or a reachable
    source request at which the provider waits indefinitely. -/
def Infinite (src : Lexical.Borrowed.Program) (pol : RunPolicy) (poll : Poller σ) (name : String)
    (xs : Actuals) (x : Store σ) :=
  Diverges (source src pol (settled poll)) name xs x ∨
    seeks (source src pol (settled poll)) (waiting poll).intent name xs x

theorem incomplete_iff {x : Store σ} {poll : Poller σ} (c : Sequential src p name target nominal true)
    (ok : c.valid xs) (fit : aligned c.proc xs) (h : HostFrame.conforms p (immediate poll)) (status : NoErrors poll) :
    ¬Converges (source src pol (settled poll)) name xs x ↔ Infinite src pol poll name xs x := by
  rw [alternative,Infinite,withheld_iff c ok h fit,pending_iff c ok fit (conforms_settled h),delayed_waiting status]

end ViveProofs.Scheduling.Admission.Dynamic.External
