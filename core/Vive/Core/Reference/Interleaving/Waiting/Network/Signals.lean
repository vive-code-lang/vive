-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Network.Links

/-! The control analysis retains publication state exactly and tracks
    whether both FIFO ends are still open. At each state the FIFO is
    either empty or full for all actors together. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Authority (Store runtime event resolve)

structure Signals where
  paired : Bool
  history : Publish.Raw 3
  deriving DecidableEq, Hashable

def signals (g : Store) : Signals := ⟨g.1.2.ends.tx && g.1.2.ends.rx,g.2.1⟩

def wait (op : Vive.Std.Operation) (r : Reader) (s : Signals) (empty_ : Bool) : Bool :=
  match cause op with
  | some .send => s.paired && !empty_
  | some .receive => s.paired && empty_
  | some .publication => (pub.prim .poll r s.history 1 matches some .wait)
  | none => false

private def next (op : Vive.Std.Operation) (s : Signals) : Signals :=
  if op matches .channel (.close _) then {s with paired := false} else s

def exchange (op : Vive.Std.Operation) (r : Reader) (s : Signals) : List (Bool × Reader × Signals) :=
  match op with
  | .publication cmd => match pub.prim cmd r s.history 1 with
    | some (.next b x g) => [(b,x,{s with history := g})]
    | _ => []
  | _ => [(true,r,next op s),(false,r,next op s)]

private theorem poll (pub_ : cause op = some .publication) : op = .publication .poll := by
  unfold cause at pub_
  split at pub_ <;> try contradiction
  · rename_i cmd
    cases cmd <;> try contradiction
    case send blocking _ => cases blocking <;> cases pub_
    case recv blocking _ => cases blocking <;> cases pub_
  · rfl

theorem waits (read : resolve slots op = .ok cmd) (stopped : runtime.prim cmd x g (event cfg) = some .wait) :
    wait op x.2.1 (signals g) g.1.2.pending.isEmpty := by
  have why := wait_requires read stopped
  unfold wait
  split
  · rename_i c
    rw [c] at why
    simp [signals,why.2.1,why.2.2.1,why.2.2.2]
  · rename_i c
    rw [c] at why
    simp [signals,why.2.1,why.2.2.1,why.2.2.2]
  · rename_i c
    cases poll c
    cases read
    have same := publication_wait stopped
    change pub.prim .poll x.2.1 g.2.1 1 = _ at same
    change (pub.prim .poll x.2.1 g.2.1 1 matches some .wait) = true
    rw [same]
  · rename_i c
    rw [c] at why
    contradiction

private theorem channelEnds (step : Channel.raw 1 op x q io = some (.next ok y h)) :
    (h.ends.tx && h.ends.rx) = if op matches .close _ then false else (q.ends.tx && q.ends.rx) := by
  cases op <;> simp only [Channel.raw] at step
  case' send b _ => cases b
  case' recv b _ => cases b
  case' close side => cases side
  all_goals repeat' first | (cases step <;> rfl) | contradiction | split at step
  all_goals cases step; simp [Channel.close_ends,Channel.Rights.drop]

private theorem channelNext (ran : runtime.prim (.inl (.channel op)) x g (event cfg) = some (.next ok y h)) :
    y.2.1 = x.2.1 ∧ signals h = next (.channel op) (signals g) := by
  obtain ⟨move,held,fixed⟩ := left ran
  change (Link.runtime System.runtime (Channel.runtime 1)).prim (.inr op) x.1 g.1 (event cfg).1 =
    some (.next ok y.1 h.1) at move
  have ends := channelEnds (right move).1
  refine ⟨by rw [held],?_⟩
  simp only [signals,fixed,ends]
  cases op <;> rfl

theorem exchanged (read : resolve slots op = .ok cmd) (ran : runtime.prim cmd x g (event cfg) = some (.next ok y h)) :
    (ok,y.2.1,signals h) ∈ exchange op x.2.1 (signals g) := by
  cases op
  case' channel => cases read
  case' sendWord =>
    obtain ⟨_,_,done_⟩ := Result.bind_ok read
    cases done_
  case' recvWord => cases read
  case publication cmd =>
    cases read
    obtain ⟨move,_,fix⟩ := right ran
    have raw := (left move).1
    change pub.prim cmd x.2.1 g.2.1 1 = some (.next ok y.2.1 h.2.1) at raw
    simp [exchange,signals,raw,fix]
  case transaction =>
    cases read
    obtain ⟨move,_,fix⟩ := right ran
    obtain ⟨_,held,fixed⟩ := right move
    cases ok <;> simp [exchange,next,signals,held,fix,fixed]
  all_goals
    obtain ⟨held,fix⟩ := channelNext ran
    cases ok <;> simp [exchange,held,fix,next]

end Vive.Core.Reference.Interleaving.Waiting.Network
