-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Unit
import Vive.C.Scalar.Header.WordHelper
import ViveProofs.Renderer.Profiles.Unit
import ViveProofs.Renderer.Motion.Entry
import ViveProofs.Renderer.Motion.Blocks

/-! Active and suspended C frames in corresponding runs. Each
    suspended parent retains the facts needed at both return sites.
    The final observation projects to the root's visible cells. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Vive.C.Scalar.Scoped (frame View)
variable {h c : Worker} {root v : View} {cur : Exit}

theorem helpers (pair : Pair h c offer) (linked : WordHelper.Linked defs c.helpers) : WordHelper.Linked defs h.helpers :=
  List.all_eq_true.mpr fun _ hit => List.all_eq_true.mp linked _ (pair.helpers hit)

abbrev atPoint (p : Pair h c offer) := position p.plan (frame h c)
abbrev Holds (p : Pair h c offer) (cur : Exit) := Live p.plan cur.label h.address cur.store
abbrev Shared (v : View) (site : Invocation) := ∀ i, i < site.args.length → v.visible i

inductive Parents (offer : Providers) (root : View) : View → List Program.Saved → List Program.Saved → Prop where
  | empty : Parents offer root root [] []
  | waiting {h c : Worker} (pair : Pair h c offer) (borrowed : (frame h c).Args site.args) (shared : Shared child site)
      (resume_ : ∀ ok t, Live pair.plan (site.exit ok) h.address (site.restore h.address s t)) (rest : Parents offer root (frame h c) cs hs) :
      Parents offer root child (⟨c,(frame h c).cut s,pair.plan.layout.call site⟩::cs) (⟨h,s,site⟩::hs)

inductive Related (offer : Providers) (root : View) : Program.State → Program.State → Prop where
  | undefined : Related offer root .undefined .undefined
  | done : Related offer root (.returned ok (root.cut s)) (.returned ok s)
  | active {h c : Worker} {cur : Exit} (pair : Pair h c offer) (held : Holds pair cur) (stack : Parents offer root (frame h c) cs hs) :
      Related offer root (.running c (atPoint pair cur) cs) (.running h cur hs)

theorem frames (p : Pair h c offer) (parents : Parents offer root (frame h c) cs hs) (init : Start p s) :
    Related offer root (.running c ⟨c.entry,(frame h c).cut s⟩ cs) (.running h ⟨h.entry,s⟩ hs) := by
  rw [←p.entry]
  exact .active (cur := ⟨h.entry,s⟩) p ⟨init,(by rw [p.firstTime]; exact True.intro),p.first⟩ parents

theorem initial (p : Pair h c offer) (hot : Worker.resolve xs sym = some h) (cold : Worker.resolve ys sym = some c)
    (init : Inputs h args) :
    Related offer (frame h c) (Program.start ys sym (c.storage args)) (Program.start xs sym (h.storage args)) := by
  rw [Program.start,Program.start,hot,cold,←Scoped.allocation p.extends_]
  exact frames p .empty (allocated p init)

theorem resumed (p : Pair h c offer) (resume_ : Live p.plan (site.exit ok) h.address (site.restore h.address s t)) (stack : Parents offer root (frame h c) cs hs)
    (send : site.restore c.address ((frame h c).cut s) z = (frame h c).cut (site.restore h.address s t)) :
    let call := p.plan.layout.call site
    Related offer root (.running c ⟨call.exit ok,call.restore c.address ((frame h c).cut s) z⟩ cs)
      (.running h ⟨site.exit ok,site.restore h.address s t⟩ hs) := by
  dsimp only
  rw [Control.restore,Control.continuation,send]
  exact .active (cur := ⟨site.exit ok,site.restore h.address s t⟩) p resume_ stack

theorem returns (parents : Parents offer root v cs hs) (ok : Bool) (s : Store) :
    Related offer root (Program.finish ok (v.cut s) cs) (Program.finish ok s hs) := by
  cases parents with
  | empty => exact .done
  | waiting p args visible keep stack => exact resumed p (keep _ _) stack (Scoped.restore args visible)

end ViveProofs.Renderer.Motion
