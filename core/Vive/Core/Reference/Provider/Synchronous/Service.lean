-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.ReplayComplete
import Vive.Core.Reference.WorkerExecution

/-! A synchronous C callback may return an ordinary
    provider reply, or unwind its current receiver and
    raise a language fault. The latter retires the other
    caller values and suspended frames before returning
    the fault with its memory and host state. Transport
    errors remain errors in the enclosing Result. -/
namespace Vive.Core.Reference.Provider.Synchronous

open Machine
open Replay (Request instruction)

abbrev Service (σ : Type) := Proc → Slots → Memory → σ → Result (Stop × Memory × σ)

def Service.ordinary (s : Service σ) : Driver σ := fun d values m host => do
  match ← s d values m host with
  | (.returned ok slots,mem,k) => return (⟨ok,slots,mem⟩,k)
  | (.fault why,_,_) => .error why

def lift (d : Driver σ) : Service σ := fun q values m host => do
  let (out,k) ← d q values m host
  return (.returned out.ok out.slots,out.mem,k)

/-- The callback’s first argument holds its current receiver. Its
    fault has already unwound that value, including any prior edits. -/
def retained (q : Request p f) : Frame :=
  match q.positions with
  | [] => f
  | receiver :: _ => {f with slots := f.slots.set! receiver none}

def disposed (q : Request p f) (stack : List Continuation) (m : Memory) :=
  (Destruction.unwindValues (retained q :: stack.map (·.caller))).foldl (fun mem v => release v mem) m

def respond (q : Request p f) (ks : List Continuation) (reply : Stop) (m : Memory) : Next :=
  match reply with
  | .returned ok slots => .next (q.continue_ ⟨ok,slots,m⟩) ks m
  | .fault why => .stop (.fault why) (disposed q ks m)

def Service.advance (s : Service σ) (p : Checked) (policy : RunPolicy)
    (f : Frame) (ks : List Continuation) (m : Memory) (host : σ) : Result (Next × σ) := do
  match ← instruction p policy f ks m with
  | .ordinary next _ => return (next,host)
  | .ask q =>
    let (answer,mem,k) ← s q.callee.decl q.values m host
    return (respond q ks answer mem,k)

def Service.run (s : Service σ) (p : Checked) (policy : RunPolicy) :
    (fuel : Nat) → Frame → List Continuation → Memory → σ → Result (Stop × Memory × σ)
  | 0,_,_,_,_ => .error "provider replay exhausted its instruction fuel"
  | fuel+1,f,ks,m,h => do
    match ← s.advance p policy f ks m h with
    | (.stop out mem,k) => return (out,mem,k)
    | (.next g tail mid,b) => s.run p policy fuel g tail mid b

variable {s : Service σ}

theorem Service.local_ (ran : Machine.advance p policy f ks m = .ok n) :
    s.advance p policy f ks m h = .ok (n,h) := by
  rw [advance,Replay.instruction_ordinary ran]; rfl

theorem Service.issued (q : Request p f) (reply : s q.callee.decl q.values m h = .ok (out,mem,k)) :
    s.advance p policy f ks m h = .ok (respond q ks out mem,k) := by
  rw [advance,q.instruction]
  simp [reply,bind,Except.bind,pure,Except.pure]

theorem Service.raised (q : Request p f) (err : s q.callee.decl q.values m h = .ok (.fault why,mem,k)) :
    s.run p policy (n+1) f ks m h = .ok (.fault why,disposed q ks mem,k) := by
  rw [run,Service.issued q err]; rfl

end Vive.Core.Reference.Provider.Synchronous
