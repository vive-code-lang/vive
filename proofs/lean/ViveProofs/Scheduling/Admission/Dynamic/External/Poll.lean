-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine
import ViveProofs.Scheduling.Admission.Dynamic.External.Signal

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (HostFrame)

/-- A call delivers a response after a finite sequence of polls.
    Each wait may update the external state. Its request packet
    and the program memory stay fixed through these waits. -/
inductive Settles (ask : σ → Result (Option Effect × σ)) : σ → Effect → σ → Prop where
  | reply (hit : ask s = .ok (some val,z)) : Settles ask s val z
  | wait (hold : ask s = .ok (none,u)) (next : Settles ask u val z) : Settles ask s val z

def NoErrors (poll : Poller σ) := ∀ name args m h, (poll name args m h).isOk

def settled (poll : Poller σ) : Provider.Oracle σ := fun key args m => Settles (poll key args m)

def immediate (poll : Poller σ) : Provider.Oracle σ :=
  fun key args m x val z => poll key args m x = .ok (some val,z)

theorem Settles.final (ran : Settles f x v z) : ∃ y, f y = .ok (some v,z) := by
  induction ran with
  | reply r => exact ⟨_,r⟩
  | wait _ _ ih => exact ih

theorem Settles.unique (ran : Settles f x a u) (second : Settles f x b v) : a = b ∧ u = v := by
  induction ran with
  | reply hit =>
    cases second <;> simp_all
  | wait held rest ih =>
    cases second <;> simp_all

theorem deterministic (poll : Poller σ) : Provider.Functional (settled poll) := fun one two => Settles.unique one two

theorem conforms_settled (typed : HostFrame.conforms p (immediate poll)) : HostFrame.conforms p (settled poll) := by
  intro n hdr found xs m host val z size sent
  obtain ⟨_,delivered⟩ := Settles.final sent
  exact typed found size delivered

def supplied (poll : Poller σ) : Poller (Cursor σ) := fun key args m x =>
  (poll key args m x.2).map fun pair => (pair.1,x.1,pair.2)

def engine (poll : Poller σ) : Engine (Cursor σ) :=
  ⟨Prod.fst,fun x => (x.1.tail,x.2),some (supplied poll)⟩

theorem after (poll : Poller σ) (f : Machine.Frame) (x : Cursor σ) :
    (engine poll).after f x = (x.1.next (request f),x.2) := by
  cases h : request f <;> simp [Engine.after,Bits.next,engine,h]

abbrev Attempt (p : Checked) (pol : RunPolicy) (poll : Poller σ) := (engine poll).step p pol
abbrev Polled (p : Checked) (pol : RunPolicy) (poll : Poller σ) := Traversal (Attempt p pol poll)

end ViveProofs.Scheduling.Admission.Dynamic.External
