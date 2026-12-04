-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Initial
import ViveProofs.Optimization.BitDemand.Worklist.Visits

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

open SSA.WordFacts.Memo (Extends)
open Vive.Core.BitDemand (Inputs Exits seed)

def Settled (c : Context) (d : Demand) (s : Cache) (v : SSA.Value) :=
  ∀ t, Extends s t →
    let r := requests c v (mask d v) t
    r.2 = t ∧ Serves d r.1

def Scheduled (c : Context) (d : Demand) (s : Cache) :=
  ∀ v, computed v → mask d v ≠ 0 → v ∈ d.pending ∨ Settled c d s v

theorem Scheduled.seed (c : Context) (inputs : Inputs) (exits : Exits) (s : Cache) :
    Scheduled c (seed c.p inputs exits) s := by
  rw [seed_eq]
  intro v comp active
  exact .inl ((Adds.perform {} _).queues v comp (by simpa [mask] using Ne.symm active))

theorem Settled.stable (h : Settled c d s v) (cache : Extends s t) (more : Grows d e) (same : mask d v = mask e v) :
    Settled c e t v := by
  intro u extend
  rw [←same]
  obtain ⟨replay,done⟩ := h u (cache.trans extend)
  exact ⟨replay,done.more more⟩

private theorem Settled.visit (d : Demand) (s : Cache) (v : SSA.Value)
    (same : mask d v = mask (perform d (requests c v (mask d v) s).1) v) :
    Settled c (perform d (requests c v (mask d v) s).1) (requests c v (mask d v) s).2 v := by
  intro t extend
  rw [←same,(requests_replay c v (mask d v) s).2 t extend]
  exact ⟨rfl,Serves.perform _ _⟩

theorem Scheduled.step (h : Scheduled c d s) (pending : d.pending = v :: tail) :
    Scheduled c (step c d s v tail).1 (step c d s v tail).2 := by
  rw [step_eq]
  let start := {d with pending := tail}
  let r := requests c v (mask d v) s
  let e := perform start r.1
  have add : Adds start e := Adds.perform _ _
  change Scheduled c e r.2
  intro w comp nz
  by_cases same : mask d w = mask e w
  · rcases h w comp (same ▸ nz) with todo | done
    · rw [pending] at todo
      rcases List.mem_cons.mp todo with rfl | rest
      · exact .inr (Settled.visit start s _ same)
      · exact .inl (add.keeps rest)
    · exact .inr (done.stable (requests_replay _ _ _ s).1 add.more same)
  · exact .inl (add.queues w comp same)

def Closed (c : Context) (d : Demand) (s : Cache) :=
  ∀ v, computed v → mask d v ≠ 0 → Settled c d s v

theorem Visits.closed (h : Visits c d s n out) (ready : Scheduled c d s) : Closed c out.1 out.2 := by
  induction h with
  | done empty => simpa [Closed,Scheduled,empty] using ready
  | next pending _ ih => exact ih (ready.step pending)

structure Solution (c : Context) (inputs : Inputs) (exits : Exits) (d : Demand) (s : Cache) : Prop where
  empty : d.pending = []
  roots : Serves d (seeds c.p inputs exits)
  closed : Closed c d s

/-- The production solver processes its finite list of outstanding
visits. Its answer includes every seed observation and every request
induced by a nonzero computed mask, even on cyclic definitions. -/
theorem solved (c : Context) (inputs : Inputs) (exits : Exits) (s : Cache) :
    let out := Vive.Core.BitDemand.solve c inputs exits s
    Solution c inputs exits out.1 out.2 := by
  obtain ⟨_,trace⟩ := terminates c (seed c.p inputs exits) s
  refine ⟨trace.empty,?_,trace.closed (.seed _ _ _ _)⟩
  apply Serves.more _ trace.growth.1
  rw [seed_eq]
  exact Serves.perform _ _

end ViveProofs.Optimization.BitDemand.Worklist
