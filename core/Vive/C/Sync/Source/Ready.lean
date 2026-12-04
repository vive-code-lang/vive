-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Provider
import Vive.C.Sync.Joined.Lifetime

/-! At a protocol phase the two handles are distinct and their exact reference counts determine the validity of the next request. Cloning needs room for a third reference. The final load and drops are valid whenever their modeled operations can execute on the concrete table. -/
namespace Vive.C.Sync.Source

open Runtime (State Choices Installed)
open Scheduled (Note)
open Atomic (Heap Request Ready)
open Joined (Pair Phase Sends)
open Native (Recipe Keys notes Batch)
variable {lib : Installed text} {e : Choices} {pair : Pair}

theorem forecast_ready (diff : pair.token ≠ pair.count)
    (op : Joined.predict pair seed at_ side = some (n,last)) : Ready (pair.scene h seed at_) n.call := by
  have key (p : Phase) : pair.scene h seed p pair.count = some ⟨p.refs,p.value pair.c seed⟩ := Joined.at_put _
  have token (p : Phase) : pair.scene h seed p pair.token = some ⟨2,p.flag⟩ := by
    simp [Pair.scene,Pair.shape,Joined.other diff]
  cases at_ <;> cases side <;> cases op
  all_goals first
    | exact .compare (key _)
    | exact .load (token _)
    | exact .store (token _)
    | exact .modify (key _)
    | exact .release (key _)
    | exact .clone (key _) (by change 2+1 < 2^64; decide)

theorem preassigned (op : Joined.predict pair seed at_ side = some (n,last)) : Assigned e h n.call := by
  cases at_ <;> cases side <;> cases op <;> trivial

theorem respond (enabled : pair.c.active seed) (diff : pair.token ≠ pair.count)
    (op : Joined.predict pair seed phase side = some (n,last)) (table : h.words = pair.scene base seed phase) :
    ∃ k, Received lib e h n k ∧ k.words = pair.scene base seed last :=
  receive lib (preassigned op) (table ▸ forecast_ready diff op) (table ▸ Joined.forecast enabled diff op)

def late (n : Note) := n.call.op = .release ∨ n.call.op = .load

private theorem accessible (turn : late n) (sent : Sends h n k) : Ready h n.call := by
  rcases n with ⟨q,ans⟩
  cases q <;> simp [late,Atomic.Request.op] at turn
  case release id =>
    cases get : h id
    · simp [Sends,Joined.query,Atomic.Request.op,Atomic.Op.expected,Atomic.Code.eval,get] at sent
    · exact .release get
  case load id =>
    cases get : h id
    · simp [Sends,Joined.query,Atomic.Request.op,Atomic.Op.expected,Atomic.Code.eval,get] at sent
    · exact .load get

private theorem assigned (turn : late n) : Assigned e h n.call := by
  rcases n with ⟨q,ans⟩
  cases q <;> first | trivial | simp [late,Atomic.Request.op] at turn

theorem released {end_ : Heap} {base : State} (batch : Batch h choices xs end_) (retire : ∀ n ∈ xs, late n)
    (input : base.words = h) : ∃ k, Events lib e base xs k ∧ k.words = end_ := by
  induction batch generalizing base with
  | done => exact ⟨base,.nil,input⟩
  | next _ sent more ih =>
    have first_ := retire _ (List.mem_cons_self ..)
    obtain ⟨_,got,after_⟩ := receive (e := e) lib (assigned first_) (input ▸ accessible first_ sent) (input ▸ sent)
    obtain ⟨k,log,done_⟩ := ih (fun a m => retire a (List.mem_cons_of_mem _ m)) after_
    exact ⟨k,.next got log,done_⟩

private theorem closing (keys : Keys) : ∀ n ∈ notes keys Recipe.closing, late n := by
  change ∀ n ∈ [Joined.dropped keys.count,Joined.dropped keys.count,Joined.dropped keys.token,Joined.dropped keys.token],late n
  simp [late,Joined.dropped,Joined.ack,Atomic.Request.op]

theorem declined (ok : Native.Fresh h keys) (table : state.words = Native.initial keys cfg h seed) :
    ∃ k, Events lib e state (notes keys Recipe.closing) k ∧ k.words = h :=
  released (Native.decline ok) (closing keys) table

theorem completed (ok : Native.Fresh h keys) (table : state.words = Native.terminal keys cfg h seed) :
    ∃ k, Events lib e state (notes keys (Recipe.after_ cfg)) k ∧ k.words = h := by
  apply released (Native.finish ok) _ table
  intro n m
  rcases List.mem_cons.mp m with rfl | mem
  · exact .inr rfl
  · exact closing keys n mem

end Vive.C.Sync.Source
