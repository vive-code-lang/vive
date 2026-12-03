-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Plan
import ViveProofs.Renderer.Motion.Schedule
import ViveProofs.Renderer.Motion.Providers
import ViveProofs.Renderer.Motion.Bindings
import ViveProofs.Renderer.Ordered.Product
import ViveProofs.Renderer.Motion.Rebase
import ViveProofs.Renderer.Peeling.Edges

/-! Definite initialization follows every control edge. The old
    contents may be indeterminate up to the assignment that fills
    the slot. Facts preserved across a call exclude borrowed slots. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {p : Plan} {w : Worker} {s t : Store} {n d : Need}

private theorem retains (keep : Retains p pc w n d b label) (ready : Ready p.keys n w.address s)
    (copy : ∀ m, Established (p.time pc) w b n m → Stored w.address t m)
    (fresh : ∀ x, defines p.offer w b label x → Set w.address t x)
    (idle : (restored? n b).isSome → t = s)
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
    rcases before m hm with ⟨prev,memories | unchanged⟩ | written
    · exact kept (fun x hx => same _ (memories x hx)) (ready.2.saved m prev)
    · rw [idle unchanged]; exact ready.2.saved m prev
    · exact copy m written

private theorem established (typed : Peeling.Declared w s) (ok : Facts n w.address s)
    (time : Ordered.Timed mark w.address s) (ran : f.exec w.address s = some out)
    (e : Established mark w (.transfer f) n m) : Stored w.address out.store m := by
  rcases e with cp | inc | put | bound
  · exact copied typed ok cp ran
  · exact rebased inc ok ran
  · exact recorded typed ok put ran
  · exact Ordered.bounded bound time typed ran

theorem reaches (typed : Peeling.Declared w s) (keep : p.keeps w pc (.transfer f)) (ok : Live p pc w.address s)
    (ran : f.exec w.address s = some out) : Live p out.label w.address out.store := by
  obtain ⟨held,timed,reach⟩ := keep _ (Peeling.edge ran)
  refine ⟨?_,Ordered.reached timed ok.time ran,reach.resolve_right (feasible ok.ready.2 ran)⟩
  exact retains held ok.ready (fun _ m => established typed ok.ready.2 ok.time ran m)
    (fun _ x => produced typed x ran) (fun h => restored h ok.ready.2 ran) fun _ stable => Peeling.preserved stable ran

abbrev Receipt (p : Plan) (site : Invocation) (a : Address) (s : Store) :=
  ∀ flag out, Filled (p.offer site.symbol) flag out → Live p (site.exit flag) a (site.restore a s out)

theorem lends (keep : p.keeps w pc (.call site)) (ok : Live p pc w.address s) : Receipt p site w.address s := by
  intro flag out provided
  obtain ⟨held,timed,reach⟩ := keep _ (Peeling.exit_edge site flag)
  refine ⟨?_,Ordered.returned timed ok.time,reach.resolve_right (by simp [Need.rejects])⟩
  apply retains held ok.ready
  · intro m h
    rcases h with cp | inc | put | bound
    · cases cp.1
    · obtain ⟨_,_,move⟩ := renews inc
      cases move with | inc _ _ shift _ => cases shift
    · cases put
    · cases bound
  · exact fun _ x => delivers_word x provided
  · intro h; cases h
  · intro i hit
    change site.referent w.address i = none at hit
    simp [Invocation.restore,hit]

end ViveProofs.Renderer.Motion
