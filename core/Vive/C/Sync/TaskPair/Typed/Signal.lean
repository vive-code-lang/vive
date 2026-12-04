-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Timers

/-! The only starvation condition for a started pair is delaying the primary before it posts cancellation. While the flag is clear, both actors remain active. Each even priority executes one required primary instruction, and the last such instruction performs the signal. All subsequent private and provider steps strictly decrease a finite measure. -/
namespace Vive.C.Sync.TaskPair.Typed

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Core.Reference Interleaving
open Core.Reference.Library.Adapter (Payload Symbol Number)
open Source (Input Obj Field Frame Demand Head Cursor field demand demands Ref Actors)
open Runtime (State Installed driver)
open Segments (Clock span)
variable {p : Core.Checked} {c : Config} {z : Bool} {x : Sample z} {r : Ref p}
open Source (Move Play priority index)
variable {tm t : Timer p} {nodes : List (Node (Head p))} {last : Last c z}

def needed (t : Timer p) := if t.phase = .waiting then List.replicate (t.wait_ .left + 1) Side.left else []

theorem waiting : needed t ≠ [] ↔ t.phase = .waiting := by
  unfold needed; split <;> simp_all

theorem Closed.both (ok : Closed last nodes) (mem : t.node ∈ nodes) (w : t.phase = .waiting) (s : Side) : t.stopped s = false := by
  simp only [Source.Timer.stopped,ok.stopped mem s,w]
  cases s <;> simp [Phase.predict]

theorem Closed.choose (ok : Closed last nodes) (mem : t.node ∈ nodes) (w : t.phase = .waiting) : t.choose side = side :=
  t.chose (ok.both mem w side)

theorem needed_step (w : t.phase = .waiting) (act : Move (rules p z) t side u rs) :
    needed u = if (needed t).head? = some side then (needed t).tail else needed t := by
  cases act
  case local_ time =>
    cases side <;> simp [needed,Source.Timer.set,w,time,List.replicate_succ] <;> exact w
  case event time pred op =>
    change t.phase.predict side = _ at pred
    rw [w] at pred
    cases side <;> cases pred <;> simp [needed,Source.Timer.post,Source.Timer.set,w,time,List.replicate_succ]

def measure (t : Timer p) := (t.phase.need.length,t.wait_ .left + t.wait_ .right)

private theorem strict (now : ph ≠ Phase.waiting) (op : Phase.predict ph side = some (q,next)) :
    next ≠ Phase.waiting ∧ next.need.length < ph.need.length := by
  cases ph <;> cases side <;> first | contradiction | (cases op; decide)

theorem decrease (ready : t.phase ≠ Phase.waiting) (act : Move (rules p z) t side u rs) :
    u.phase ≠ Phase.waiting ∧ Prod.Lex (· < ·) (· < ·) (measure u) (measure t) := by
  cases act
  case local_ time =>
    refine ⟨ready,Prod.Lex.right _ ?_⟩
    cases side <;> simp [Source.Timer.set,time]
  case event time pred op =>
    obtain ⟨ok,drop⟩ := strict ready pred
    exact ⟨ok,Prod.Lex.left _ _ drop⟩

def Finished (t : Timer p) (last : Last c z) (clk : Clock) (i : Nat) :=
  ∃ n rs u, Play (rules p z) t (span clk i n) rs u ∧ Arrived u last

private theorem step (m : Move (rules p z) t (t.choose (priority (clk i))) u pre) (h : Finished u last clk (i+1)) :
    Finished t last clk i := by
  obtain ⟨n,rs,k,run,ret⟩ := h
  exact ⟨n+1,pre++rs,k,.next m run,ret⟩

theorem Closed.settled (ok : Closed last nodes) (t : Timer p) (mem : t.node ∈ nodes)
    (done_ : t.phase ≠ .waiting) (clk : Clock) (i : Nat) : Finished t last clk i := by
  cases end_ : t.done
  · obtain ⟨u,rs,move_⟩ := ok.available mem (t.chooses end_ (priority (clk i)))
    obtain ⟨good,drop⟩ := decrease done_ move_
    exact step move_ (Closed.settled ok u (stays move_ ok mem) good clk (i+1))
  · exact ⟨0,[],t,.nil,ok.arrived mem end_⟩
termination_by measure t
decreasing_by exact drop

end Vive.C.Sync.TaskPair.Typed
