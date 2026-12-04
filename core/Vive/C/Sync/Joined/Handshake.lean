-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Progress

/-! Removing the two inert polling events from a completed invocation leaves exactly seven primitive operations in order. The first add precedes the winning CAS, which precedes the store, the set-token load, the cleanup add and the final release. An arbitrary number of mismatches and clear-token reads contributes no mutation. -/
namespace Vive.C.Sync.Joined

open Scheduled (Note)
variable {p : Pair}

def significant (n : Note) := match n.call with
  | .compare _ expect _ => n.reply.output == some expect
  | .load _ => n.reply.output != some 0
  | _ => true

def Phase.completed : Phase → Nat
  | .entry => 0 | .cloned => 1 | .ready => 2 | .matched => 3
  | .cancelled => 4 | .observed => 5 | .cleaned => 6 | .done => 7

def handshake (p : Pair) (seed : UInt64) :=
  [cloned p.count,added p.count p.c.before_ seed,compared p.count p.c.start p.c.goal p.c.start,sent p.token,
   loaded p.token 1,added p.count p.c.cleanup p.c.goal,dropped p.count]

def required (p : Pair) (seed : UInt64) (phase : Phase) := (handshake p seed).drop phase.completed

private theorem note (active : p.c.active seed) (pred : predict p seed stage side = some (x,last)) :
    (if significant x then x :: required p seed last else required p seed last) = required p seed stage := by
  cases stage <;> cases side <;> cases pred <;> try rfl
  all_goals simp [significant,compared,val,active.1,required,handshake,Phase.completed]

theorem Journal.ordered (active : p.c.active seed) (trace : Journal p seed stage xs) :
    xs.filter significant = required p seed stage := by
  induction trace with
  | done => rfl
  | step _ pred _ ih =>
    rw [List.filter_cons,ih]
    exact note active pred

end Vive.C.Sync.Joined
