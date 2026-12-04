-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Progress

/-! Progress under fairness of the actual scheduler priorities. Either actor may be delayed for a finite interval. Until a strict decrease, the required actor stays the same, so its next priority suffices. Lexicographic induction reaches both returns. The ordinary increasing sequence of priorities is fair at every starting index. -/
namespace Vive.C.Sync.Source

open Core.Reference.Interleaving.Segments (Clock span span_more span_add)
open Joined (Side)
variable {p : Core.Checked} {nodes : List (Node p)} {clk : Clock}

def Fair (clk : Clock) := Joined.Fair (priority ∘ clk)

theorem roundRobin : Fair id := by
  intro i s
  cases s
  · exact ⟨i+i,by omega,by simp [priority]; omega⟩
  · exact ⟨i+i+1,by omega,by simp [priority]; omega⟩

private theorem sooner (graph : Closed cfg seed last nodes) (t : Timer p) (mem : t.node ∈ nodes) (i delay : Nat)
    (chosen : priority (clk (i+delay)) = focus t.phase) :
    ∃ n rs u, Tour cfg seed t (span clk i n) rs u ∧ (u.done ∨ Decreased t u) := by
  cases completed : t.done with
  | true => exact ⟨0,[],t,.nil,.inl completed⟩
  | false =>
    obtain ⟨u,rs,step_⟩ := graph.available mem (t.chooses completed (priority (clk i)))
    rcases step_.progress graph mem with down | ⟨phase,same,peer⟩
    · exact ⟨1,_,u,.next step_ .nil,.inr down⟩
    · cases delay with
      | zero => exact (peer chosen).elim
      | succ k =>
        have hit : priority (clk (i+1+k)) = focus u.phase := by
          rw [phase,show i+1+k = i+(k+1) by omega,chosen]
        obtain ⟨n,more,v,tour,progress⟩ := sooner graph u (step_.stays graph mem) (i+1) k hit
        refine ⟨n+1,rs++more,v,.next step_ tour,?_⟩
        simpa only [Decreased,same] using progress

theorem Closed.fair (graph : Closed cfg seed last nodes) (fair_ : Fair clk) (i : Nat)
    (t : Timer p) (mem : t.node ∈ nodes) : ∃ n rs u, Tour cfg seed t (span clk i n) rs u ∧ Arrived u last := by
  obtain ⟨j,le,focus_⟩ := fair_ i (focus t.phase)
  have hit : priority (clk (i+(j-i))) = focus t.phase := by rw [show i+(j-i) = j by omega]; exact focus_
  obtain ⟨n,xs,u,past,stop|drop⟩ := sooner graph t mem i (j-i) hit
  · exact ⟨n,xs,u,past,graph.arrived (past.stays graph mem) stop⟩
  · obtain ⟨m,ys,v,future,done_⟩ := Closed.fair graph fair_ (i+n) u (past.stays graph mem)
    exact ⟨n+m,xs++ys,v,by rw [span_add]; exact past.append future,done_⟩
termination_by t.measure
decreasing_by exact drop

end Vive.C.Sync.Source
