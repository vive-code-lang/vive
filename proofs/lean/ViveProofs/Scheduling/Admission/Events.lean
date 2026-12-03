-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Replay

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Vive.Compiler.Correspondence.Tasks.History (Recorded Stamp at_leaf)
open Vive.Compiler.Correspondence.Scheduling (driven)
open Interleaving
open Scheduler (Activation)

variable {driver : Hosted.Driver σ}

/-- Recover the host decision that was consulted at each gate
    from the event address and original active frame. -/
def Seen (policy : RunPolicy) (vote : Nat → Activation → Bool) (s : Stamp) :=
  ∀ a, s.before = .active a → gate a → ∃ tick, issued s.after = launch policy a (vote tick a)

theorem observed (ok : Closed p) (run : Recorded (driven driver p cfg policy vote) Prod.fst t w ticks log u v) :
    ∀ s ∈ log, Seen policy vote s := by
  induction run with
  | nil => simp
  | @cons tick x y mid z ticks rest done last one more ih =>
    intro s mem
    rcases List.mem_cons.mp mem with rfl | m
    · intro a h hit
      have move := at_leaf (world := Prod.fst) one h
      unfold driven at move
      rw [select ok] at move
      unfold Except.map at move
      split at move <;> try contradiction
      rename_i pair_ actual
      have flag := atGate hit actual
      have same := congrArg Prod.fst (Except.ok.inj move)
      exact ⟨_,same ▸ flag⟩
    · exact ih s m

theorem Mask.chosen {ds : Mask} (ok : Closed p)
    (run : Recorded (driven driver p cfg policy (fun _ => ds.admit)) Prod.fst t w ticks log u v) :
    ds.agrees policy log := by
  intro s mem
  have h := observed ok run s mem
  unfold compatible
  split
  · rename_i a eq
    intro here
    obtain ⟨_,hit⟩ := h a eq here
    exact hit.trans (ds.assigned policy a here)
  · trivial

end ViveProofs.Scheduling.Admission
