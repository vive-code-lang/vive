-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Schedule
import Vive.C.Sync.Native.Paths

/-! For a successful launch, the actual private C result exists exactly when the primitive selectors cover the handshake. Its status is success, the returned word is the replacement plus the cleanup increment and the physical table is restored. Each finite selector prefix has the precise corresponding protocol phase; a fair infinite selector reaches a return in finitely many interactions. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Program Return concrete)
open Joined (Side Config)
open Atomic (Heap)
variable {p : Program} {x : Keys} {h : Heap} {cfg : Config} (plan : Plan p sym cfg seed)
  (lib : Atomic.Checked text) (fit : bound p ≤ n) (free : Fresh h x) (enabled : cfg.active seed)

def collected (x : Keys) (cfg : Config) (seed : UInt64) (order : List Side) :=
  notes x (Recipe.opening seed) ++ (Joined.trace (x.pair cfg) seed .entry order ++ notes x (Recipe.after_ cfg))

include plan lib fit free enabled

theorem Plan.launched (order : List Side) :
    run p n text sym (allocations x true true) true order h =
      if Joined.after_ .entry order = .done then some (answer (some cfg.final_) (collected x cfg seed order) h) else none := by
  have pre := plan.opening lib fit free
  let branch := Bind.branch x.env.map plan.fork
  have begin_ := entered plan.actors x (room fit)
  obtain ⟨v,finished_,phase,visit_⟩ := plan.closure.starts (h := h) (room fit) lib enabled free.different order
  change schedule p n text (plan.team.map x) (initial x cfg h seed) order = _ at visit_
  rw [run_eq,pre]
  simp only [Option.bind,go,together,Bool.not_true,Bool.false_eq_true,↓reduceIte,begin_,bind,visit_]
  by_cases reached : Joined.after_ .entry order = .done
  · have done_ := phase.trans reached
    have cells : v.team = completion := by simpa [Finished,done_] using finished_
    obtain ⟨at_,join_,end_⟩ := Option.bind_eq_some.mp plan.joined
    have last := resume_path lib fit end_ (finish (seed := seed) free) (by change 5 ≤ 5; decide)
    have capture := rejoined join_ x
    have table : scene x cfg h seed v = terminal x cfg h seed := by unfold terminal scene; rw [done_]
    rw [if_pos reached,cells,capture,table]
    simp [last,answer,Run.prepend,collected]
  · have incomplete : ¬v.phase = .done := by simpa [phase] using reached
    have cells : ¬(v.team.map x).stopped := by simpa [Finished,incomplete] using finished_
    rw [if_neg reached,unfinished cells]
    rfl

theorem Plan.completes (ord : Joined.Covers .entry choices) :
    run p n text sym (allocations x true true) true choices h =
      some (answer (some cfg.final_) (collected x cfg seed choices) h) := by
  rw [plan.launched lib fit free enabled,if_pos (Joined.covers_iff.mp ord)]

theorem Plan.fair (ticks : Nat → Side) (fair : Joined.Fair ticks) (now : Nat) :
    ∃ k, let seq := Joined.selection ticks now k
      run p n text sym (allocations x true true) true seq h =
        some (answer (some cfg.final_) (collected x cfg seed seq) h) := by
  obtain ⟨k,ok⟩ := fair.terminates now .entry
  exact ⟨k,plan.completes lib fit free enabled (Joined.covers_iff.mpr ok)⟩

end Vive.C.Sync.Native
