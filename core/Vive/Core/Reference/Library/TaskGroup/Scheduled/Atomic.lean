-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Observer

/-! Replay a checked token method in its scheduled call frame.
    Its sole observed effect is the atomic operation that
    supplied the public result. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval Observe Selection)
open Interleaving.Hosted (Driver)
open Dialogue (Exchange)
variable {d : Driver σ}

open Cancellation (Emitted Response packed)
open Dialogue (Published visible)
variable {op : Cancellation.Operation} {id : UInt64}

variable {o : Observe Mark} [TokenObserver o] (pub : Provider.Supplies p (oracle d) Published)
include pub

theorem checked (f : Atomic p dst .check) (r : Selection p f.name)
    (actual : observedCall o d p policy f.proc (alone (packed id)) log tag slots) :
    ∃ w, tag = (w == 0) ∧ Prefix (alone (packed id)) slots ∧ log = [.atomic (.load id w)] := by
  obtain ⟨e,resp,seen⟩ := sensed (id := id) pub f r actual
  generalize eq : visible _ _ = result_ at resp
  cases resp
  obtain ⟨ok,returned⟩ := visible_prefix (expected := alone (packed id)) eq
  exact ⟨_,ok,returned,seen⟩

theorem signalled (f : Atomic p dst .request) (r : Selection p f.name)
    (actual : observedCall o d p policy f.proc (alone (packed id)) log tag slots) :
    tag = true ∧ Prefix (alone (packed id)) slots ∧ log = [.atomic (.set id)] := by
  obtain ⟨e,resp,seen⟩ := sensed (id := id) pub f r actual
  generalize eq : visible _ _ = result_ at resp
  cases resp
  obtain ⟨ok,returned⟩ := visible_prefix (expected := alone (packed id)) eq
  exact ⟨ok,returned,seen⟩

theorem tokenClone (f : Atomic p dst .clone) (r : Selection p f.name)
    (actual : observedCall o d p policy f.proc (raw (packed id)) log tag slots) :
    tag = true ∧ Prefix (duplicate (packed id)) slots ∧ log = [.atomic (.cloned id)] := by
  obtain ⟨e,resp,seen⟩ := sensed (id := id) pub f r actual
  generalize eq : visible _ _ = result_ at resp
  cases resp
  obtain ⟨ok,returned⟩ := visible_prefix (expected := duplicate (packed id)) eq
  exact ⟨ok,returned,seen⟩

theorem tokenRelease (f : Atomic p dst .release) (r : Selection p f.name)
    (actual : observedCall o d p policy f.proc (alone (packed id)) log tag slots) :
    tag = true ∧ Prefix (gone) slots ∧ log = [.atomic (.released id)] := by
  obtain ⟨e,resp,seen⟩ := sensed (id := id) pub f r actual
  generalize eq : visible _ _ = result_ at resp
  cases resp
  obtain ⟨ok,returned⟩ := visible_prefix (expected := gone) eq
  exact ⟨ok,returned,seen⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
