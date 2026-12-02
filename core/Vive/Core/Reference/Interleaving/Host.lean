-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Transfers
import Vive.Core.Reference.Provider.Transport
import Vive.Core.Reference.Provider.Ownership

/-! The host may suspend at a prepared native call or supply an
    ordinary exit. Scheduler.visit still selects and joins every task. -/
namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open FrameOccupancy

abbrev Driver (σ : Type) := Proc → Slots → Memory → σ → Result (Option Effect × σ)

/-- Only a selected active frame may consult the host. A waiting
    provider has no effect on the frame, stack or Reference memory. -/
inductive Activity (driver : Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy)
    (a : Activation) (w : World) (host : σ) : Task → World → σ → Prop where
  | ordinary (run : Scheduler.active p cfg policy a w = .ok (task,next)) :
      Activity driver p cfg policy a w host task next host
  | waiting (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name types args windows) yes no))
      (prepared : prepareCall a.frame.slots args windows = .ok (some (actual,parents)))
      (resolved : Machine.findProc p name = .ok callee) (native : callee.decl.nativeLeaf = some leaf)
      (waiting : driver callee.decl actual w.memory host = .ok (none,after)) :
      Activity driver p cfg policy a w host (.active a) w after
  | returned (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name types args windows) yes no))
      (prepared : prepareCall a.frame.slots args windows = .ok (some (actual,parents)))
      (resolved : Machine.findProc p name = .ok callee) (native : callee.decl.nativeLeaf = some leaf)
      (reply : driver callee.decl actual w.memory host = .ok (some out,after)) :
      Activity driver p cfg policy a w host (.active {a with frame := Provider.resume a.frame args parents yes no out})
        {w with memory := out.mem} after

def observe (driver : Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy)
    (a : Activation) (w : World) (host : σ) :
    Result {v : Task × World × σ // Activity driver p cfg policy a w host v.1 v.2.1 v.2.2} :=
  match actual : Scheduler.active p cfg policy a w with
  | .ok (t,next) => .ok ⟨(t,next,host),.ordinary actual⟩
  | .error why =>
    match site : a.frame.proc.code[a.frame.pc]? with
    | some (.step (.call name _ xs ws) yes no) =>
      match prep : prepareCall a.frame.slots xs ws, found : Machine.findProc p name with
      | .ok (some (slots,parents)), .ok child =>
        match native : child.decl.nativeLeaf with
        | some _ =>
          match ran : driver child.decl slots w.memory host with
          | .error reason => .error reason
          | .ok (none,after) => .ok ⟨(.active a,w,after),.waiting site prep found native ran⟩
          | .ok (some out,after) =>
            .ok ⟨(.active {a with frame := Provider.resume a.frame xs parents yes no out},{w with memory := out.mem},after),
              .returned site prep found native ran⟩
        | none => .error why
      | _,_ => .error why
    | _ => .error why

def advance (driver : Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy)
    (a : Activation) (w : World × σ) : Result (Task × World × σ) :=
  (observe driver p cfg policy a w.1 w.2).map Subtype.val

/-- The caller may independently decline a conditional launch. Workers
    already running and unconditional launches still use the ordinary step. -/
def select (driver : Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy)
    (admit : Activation → Bool) (a : Activation) (state : World × σ) : Result (Task × World × σ) :=
  if (a.frame.proc.code[a.frame.pc]? matches some (.step .joinStart ..)) &&
      !a.frame.proc.decl.body[a.frame.pc]!.totalFork && !admit a then
    (Scheduler.active p cfg {policy with admitParallel := false} a state.1).map fun (task,w) => (task,w,state.2)
  else advance driver p cfg policy a state

abbrev step (driver : Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy)
    (tick : Nat) (state : World × σ) (t : Task) (admit : Activation → Bool := fun _ => true) :=
  Scheduler.visit (select driver p cfg policy admit) tick state t

def run (driver : Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy)
    (t : Task) (w : World × σ) (ticks : List Nat) (admit : Nat → Activation → Bool := fun _ _ => true) :
    Result (Task × World × σ) :=
  match ticks with
  | [] => .ok (t,w)
  | tick :: rest => do
    let (t,w) ← step driver p cfg policy tick w t (admit tick)
    run driver p cfg policy t w rest admit

/-- The obligation applies only to typed arguments, and to declarations
    that the worker graph actually names. No liveness is presumed. -/
def Respondent (p : Checked) (names : List String) (driver : Driver σ) : Prop :=
  ∀ name ∈ names, ∀ q, p.findProc? name = some q → q.decl.nativeLeaf.isSome = true →
    ∀ args m host out next, driver q.decl args m host = .ok (some out,next) →
      FrameOccupancy.Composition.Inputs p.records q.decl args →
        Provider.Contract (Provider.stored p.records) q.decl args m out

end Vive.Core.Reference.Interleaving.Hosted
