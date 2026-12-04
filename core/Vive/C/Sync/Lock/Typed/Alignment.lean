-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Physical
import Vive.C.Sync.Lock.Ordinary
import Vive.Core.Native.ObjectC.Buffers.Policy

/-! Relate provider decisions at corresponding physical and typed calls. Only reached packets constrain the source driver. The permission to reserve the one payload in the typed machine agrees with the actual allocator through the buffer provisioning theorem. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}

variable {v : Values UInt64} {service : Service} {h : Heap} {base : Table}

def FreshKeys (h : Heap) (t : Table) := ∀ k, h.shared k = none → t k = none

private theorem legal_keys {pick : Option UInt64} (names : FreshKeys h base) (ok : Lock.legal h.shared pick) : legal base pick :=
  fun k eq => ⟨names k (ok k eq).1,(ok k eq).2⟩

private theorem permits_ (names : FreshKeys h base) (q : Packet UInt64)
    (supply : compatible h actor ((Message.raw q).physical v) choice) : permits base actor q choice.source := by
  cases q <;> first | exact supply | (rename_i val; cases val <;> try exact supply)
  exact ⟨legal_keys names supply.1,supply.2⟩

def desired (v : Values UInt64) (port : Service) (i : Nat) (pkt : Packet UInt64) :=
  (port i ((Message.raw pkt).physical v).request).source

def Reads (lib : Installed text) (v : Values UInt64) (srv : Service) (e : Services) (s : Host) (i : Nat) : List (Message UInt64) → Prop
  | [] => True
  | .local_ _ :: xs => Reads lib v srv e s (i+1) xs
  | .raw r :: xs => r.given e s = desired v srv i r ∧ ∀ k, Issued lib e s r k → Reads lib v srv e k (i+1) xs

theorem Reads.provides (same : Reads lib v service e caller i xs) (names : FreshKeys h base)
    (plan : offers h actor service i (xs.map (Message.physical v))) : Provides lib e base actor caller xs := by
  induction xs generalizing caller i with
  | nil => trivial
  | cons msg xs ih =>
    cases msg with
    | local_ _ => exact ih same plan.2
    | raw pkt =>
      refine ⟨?_,fun k sent => ih (same.2 k sent) plan.2⟩
      rw [same.1]
      exact permits_ names pkt plan.1

open Vive.Core.Native.ObjectC.Buffers (Provision status)

abbrev Allocator (service : Service) (pol : Core.RunPolicy) (m : Memory) := Provision (service 0 .init).alloc pol m 1 8

theorem funded (ok : Allocator service pol m) : (Core.Reference.request pol m 1).1 = (service 0 .init).data.isSome := by
  have hh := status ok
  change _ = (Core.Reference.request pol m 1).1 at hh
  rw [←hh]
  change (Resources.Growth.call _ _ 8 1).published.isSome = _
  simp [Resources.Growth.call,Choices.alloc]

theorem wanted (supply : offers h actor service 0 (v.events k)) : (service 0 .init).data.isSome = needed k := by
  cases k
  · have eq : (service 0 .init).data = none := supply.1
    rw [eq]; rfl
  all_goals
    have eq : (service 0 .init).data = some v.ptr := supply.1
    rw [eq]; rfl

theorem fit (supply : offers h actor service 0 (v.events k)) (allow : Lock.Ready h ids k)
    (funds : Allocator service pol m) (names : FreshKeys h base) : Valid pol m base ids k := by
  refine ⟨(funded funds).trans (wanted supply),?_⟩
  cases k <;> first | trivial | exact ⟨names _ allow.2.1,allow.2.2⟩

end Vive.C.Sync.Lock.Typed
