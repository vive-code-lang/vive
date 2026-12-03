-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Client.Slots

/-! After token creation the client receives the paired
    callback receipt, computes its selected scalar and
    closes the temporary token. -/
namespace Vive.Core.Reference.Library.TaskPair.Client

open Dialogue (Env)
open Dialogue.Stages (Point)
open Interleaving.CallTree (boundary cut projectedOracle)
open Interleaving.Hosted (Driver)
open Cancellation (Registry)
open Cooperative (status)
variable {e : Env} {key w : UInt64}open Cooperative (states Receipt)
open Dialogue.Stages (Runs)
open Machine (Stop)
variable {d : Driver σ} {load : σ → Registry} {base : Registry}
  (s : Plan p q) (given : TaskPair.Contract p (projectedOracle d load))

inductive Response (s : Plan p q) (base : Registry) (memory : Memory) (input_ : UInt64) : Bool → Slots → Prop
  | refused : Response s base memory input_ false (args input_)
  | complete {id_ : UInt64} (fresh : base id_ = none)
      (pair : Receipt s.methods.pair.linked id_ input_ input_ 0 0 memory (states base id_ 0 0) returned final_ log) :
      Response s base memory input_ true (result input_ (s.values.answer returned.ok input_))

def Post (s : Plan p q) (base : Registry) (m : Memory) (w : UInt64) (stop : Stop) (mem : Memory) (last : Registry) :=
  mem = m ∧ last = base ∧ ∃ tag slots, TaskGroup.Lane.ReturnsAs stop tag slots ∧ Response s base m w tag slots

abbrev executes (d : Driver σ) (load : σ → Registry) (p q) (policy) (pt : Point) :=
  Runs pt (boundary p) q (cut d load p policy)

private theorem bits (h : host = Cooperative.resultState (states base key 0 0) key 0 0 w w tag) :
    ∃ bits, host = states base key 0 bits := by
  rw [h]
  cases tag
  · exact ⟨0,rfl⟩
  · exact ⟨Cooperative.finalBits w w 0,TaskGroup.put_twice⟩

include given

private theorem finish (ready : Ready e 1 key w) (fresh : base key = none)
    (r : Return s.methods q pt (s.values.out ran (status w)))
    (exec : executes d load p q policy pt e (states base key 0 bit) stop mem after) :
    mem = e.mem ∧ after = base ∧ TaskGroup.Lane.ReturnsAs stop true (result w (s.values.answer ran w)) := by
  obtain ⟨reply,k,sent,resume_⟩ := r.release.responds exec
  rw [ready.available] at sent
  obtain ⟨memory,yes,layout,rfl⟩ := s.methods.releaseReply given fresh sent
  have path := resume_ unused rfl layout
  rw [yes] at path
  obtain ⟨_,eq,see,done_,last⟩ := r.done_ path
  rw [(ready.bound (out := reply)).answer s.values ran] at see
  exact ⟨done_.trans memory,last,_,eq,see⟩

theorem Plan.created (ready : Ready e 0 key w) (fresh : base key = none)
    (exec : executes d load p q policy (s.opened.next true (available 0)) e (states base key 0 0) stop mem after) :
    Post s base e.mem w stop mem after := by
  obtain ⟨out,k,sent,resume_⟩ := s.both.responds exec
  rw [ready.pairs] at sent
  have came := (Interleaving.CallTree.cut_at s.methods.call.found s.methods.plain).mp sent
  obtain ⟨_,paired⟩ := s.methods.pair.linked.returned given Cooperative.states_at came
  let cells := s.values.reply out.ok (status w)
  have observed := (ready.bound (out := out)).receives s out.ok
  have width : cells.size = (pairArgs 0).size := by unfold cells Values.reply; split <;> rfl
  have path := resume_ cells width (observed.symm ▸ paired.results)
  obtain ⟨bits_,same⟩ := bits paired.flag
  rw [same] at path
  obtain ⟨memory,last,values⟩ := finish s given ready.bound fresh (s.result out.ok (status w)) path
  exact ⟨memory.trans paired.memory,last,true,_,values,.complete fresh paired⟩

end Vive.Core.Reference.Library.TaskPair.Client
