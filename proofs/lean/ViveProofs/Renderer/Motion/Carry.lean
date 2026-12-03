-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Plan
import ViveProofs.Renderer.Motion.Aliases
import ViveProofs.Renderer.Peeling.Edges

/-! Definite initialization follows every control edge. The old
    contents may be indeterminate up to the assignment that fills
    the slot. Facts preserved across a call exclude borrowed slots. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {p : Plan} {w : Worker} {s t : Store} {n d : Need}

private theorem retains (keep : Retains p w n d b) (ready : Ready p.keys n w.address s)
    (copy : ∀ m, Copied w b n m → Stored w.address t m)
    (fresh : ∀ x, Produced w b x → Set w.address t x)
    (same : ∀ i, Vive.C.Scalar.Peeling.Stable w.address i b → t i = s i) : Ready p.keys d w.address t := by
  obtain ⟨reserves,before,uses⟩ := keep
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simpa only [Reserved,same _ (reserves x hx)] using ready.1 x hx
  · intro x hx
    rcases uses x hx with yes | ⟨mem,held⟩
    · exact fresh x yes
    · simpa only [Set,same _ held] using ready.2.inputs x mem
  · intro m hm
    rcases before m hm with ⟨prev,memories⟩ | written
    · exact kept (fun x hx => same _ (memories x hx)) (ready.2.saved m prev)
    · exact copy m written

theorem reaches (typed : Peeling.Declared w s) (keep : p.keeps w pc (.transfer f)) (ok : Ready p.keys (p.need pc) w.address s)
    (ran : f.exec w.address s = some out) : Ready p.keys (p.need out.label) w.address out.store :=
  retains (keep _ (Peeling.edge ran)) ok (fun _ m => copied typed ok.2 m ran)
    (fun _ x => produced typed x ran) fun _ stable => Peeling.preserved stable ran

abbrev Receipt (p : Plan) (site : Invocation) (a : Address) (s : Store) :=
  ∀ flag out, Ready p.keys (p.need (site.exit flag)) a (site.restore a s out)

theorem lends (keep : p.keeps w pc (.call site)) (ok : Ready p.keys (p.need pc) w.address s) : Receipt p site w.address s := by
  intro flag out
  apply retains (keep _ (Peeling.exit_edge site flag)) ok
  · intro i h; cases h.1
  · intro i h; cases h.1
  · intro i hit
    change site.referent w.address i = none at hit
    simp [Invocation.restore,hit]

end ViveProofs.Renderer.Motion
