-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Plan
import ViveProofs.Renderer.Motion.Schedule
import ViveProofs.Renderer.Motion.Providers
import ViveProofs.Renderer.Motion.Aliases
import ViveProofs.Renderer.Motion.Rebase
import ViveProofs.Renderer.Peeling.Edges

/-! Definite initialization follows every control edge. The old
    contents may be indeterminate up to the assignment that fills
    the slot. Facts preserved across a call exclude borrowed slots. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {p : Plan} {w : Worker} {s t : Store} {n d : Need}

private theorem retains (keep : Retains p w n d b label) (ready : Ready p.keys n w.address s)
    (copy : ∀ m, Established w b n m → Stored w.address t m)
    (fresh : ∀ x, defines p.offer w b label x → Set w.address t x)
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

private theorem established (typed : Peeling.Declared w s) (ok : Facts n w.address s)
    (ran : f.exec w.address s = some out) (e : Established w (.transfer f) n m) : Stored w.address out.store m :=
  e.elim (fun h => copied typed ok h ran) (fun h => rebased h ok ran)

theorem reaches (typed : Peeling.Declared w s) (keep : p.keeps w pc (.transfer f)) (ok : Live p pc w.address s)
    (ran : f.exec w.address s = some out) : Live p out.label w.address out.store := by
  obtain ⟨held,timed⟩ := keep _ (Peeling.edge ran)
  refine ⟨?_,Ordered.reached timed ok.2 ran⟩
  exact retains held ok.1 (fun _ m => established typed ok.1.2 ran m)
    (fun _ x => produced typed x ran) fun _ stable => Peeling.preserved stable ran

abbrev Receipt (p : Plan) (site : Invocation) (a : Address) (s : Store) :=
  ∀ flag out, Filled (p.offer site.symbol) flag out → Live p (site.exit flag) a (site.restore a s out)

theorem lends (keep : p.keeps w pc (.call site)) (ok : Live p pc w.address s) : Receipt p site w.address s := by
  intro flag out provided
  obtain ⟨held,timed⟩ := keep _ (Peeling.exit_edge site flag)
  refine ⟨?_,Ordered.returned timed ok.2⟩
  apply retains held ok.1
  · intro m h
    cases h with
    | inl cp => cases cp.1
    | inr inc => obtain ⟨_,_,h⟩ := renews inc; cases h
  · exact fun _ x => delivers_word x provided
  · intro i hit
    change site.referent w.address i = none at hit
    simp [Invocation.restore,hit]

end ViveProofs.Renderer.Motion
