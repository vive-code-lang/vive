-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Moves

/-! # Relating a provider’s lock account to the worker tree

    Acquisition adds one held lock on success. Release removes
    one on success. Other replies and suspensions preserve the
    count. The rule applies only at requests in the actual trace. -/
namespace ViveProofs.Concurrency.Locking
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

variable {σ : Type}

def Delta (k : Option Kind) (ok : Bool) (before after : Nat) :=
  match k,ok with
  | some .acquire,true => after = before + 1
  | some .release,true => after + 1 = before
  | _,_ => after = before

def transfer (count : σ → Nat) : External.Rule σ :=
  fun call before reply after => match reply with
    | none => count after = count before
    | some out => Delta (kind call.declaration) out.ok (count before) (count after)

def Accounted (count : σ → Nat) (driver : Driver σ) :=
  ∀ {d args m host val after}, driver d args m host = .ok (val,after) → transfer count ⟨d,args,m⟩ host val after

theorem restricted (count : σ → Nat) (driver : Driver σ) : Accounted count (External.restricted (transfer count) driver) :=
  fun h => ((External.restricted_ok (r := ⟨_,_,_⟩)).mp h).2

theorem adjustment (move : Delta (some k) tag before after) (able : Kind.allowed k held) (value : before = held.toNat + outside) :
    after = (k.after held tag).toNat + outside := by
  cases k <;> cases held <;> cases tag <;> simp_all [Kind.allowed,Kind.after,Delta] <;> omega

end ViveProofs.Concurrency.Locking
