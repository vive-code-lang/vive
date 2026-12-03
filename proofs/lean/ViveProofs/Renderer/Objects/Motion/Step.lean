-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Motion.Point
import ViveProofs.Renderer.Objects.Motion.Capture

namespace ViveProofs.Renderer.Objects.Motion
open Vive.C.Objects.Motion
open Vive.C.Objects.Machine (Slots Code Frame)
open Vive.C.Scalar (Invocation)
open Vive.C.Objects.Group (Route)

open Vive.C.Objects.Group (advance)
variable {h : Body} {c : Code} {f : Frame}

private theorem prepared (p : Pair h c) (before : Ready h.code.worker.vars f.slots cache (p.plan.need f.label))
    (known : h.fetch f.label = some stmt) (rule : Prior p.plan f.label stmt next) :
    ∃ aux, step hot base ⟨h,cache⟩ f ks = .go ⟨h,aux⟩ {f with label := next} ks ∧
      Ready h.code.worker.vars f.slots aux (p.plan.need next) := by
  cases rule with
  | skip cover =>
    exact ⟨cache,by simp only [step,known]; rfl,enough before cover⟩
  | capture m rule =>
    obtain ⟨aux,made,seen⟩ := capture m before rule
    exact ⟨aux,by simp [step,known,made],seen⟩

abbrev moving hot base := advance (step hot base)
abbrev baseline cold base := Vive.C.Objects.Group.walk cold base

/-- One ordinary label corresponds to one or two physical labels.
    At a private declaration or latch, the first step preserves the
    public frame and the second performs the matching operation. -/
theorem paired (all : Catalog hot cold) (prev : Together x y) :
    Together (moving hot base 1 x) (baseline cold base 1 y) ∨
      Together (moving hot base 1 x) y ∧ Together (moving hot base 2 x) (baseline cold base 1 y) := by
  cases prev with
  | undefined => exact .inl .undefined
  | fault => exact .inl .fault
  | returned => exact .inl .returned
  | @active h c cache hk ck f p ready stack =>
    have point := p.site f.label
    unfold Site at point
    generalize a : h.fetch f.label = src, b : Vive.C.Objects.Group.lookup c (p.plan.label f.label) = dst at point
    cases point with
    | absent =>
      left
      simp only [moving,baseline,Vive.C.Objects.Group.walk,advance,step,Vive.C.Objects.Group.step,mapped,a,b]
      exact .undefined
    | direct same => exact .inl (matched p stack all ready a b same)
    | @prepare item next raw old init back read_ ok =>
      obtain ⟨aux,did,after_⟩ := prepared (hot := hot) (base := base) (ks := hk) p ready a init
      let g := {f with label := next}
      have eq : mapped p g = mapped p f := by simp [mapped,g,back]
      have b' : Vive.C.Objects.Group.lookup c (p.plan.label g.label) = some old := by simpa [g,back] using b
      have pos := Together.active (f := g) p after_ stack
      have next_ := matched (f := g) (base := base) p stack all after_ read_ b' ok
      rw [eq] at pos next_
      right
      simp only [moving,baseline,Vive.C.Objects.Group.walk,advance,did]
      exact ⟨pos,next_⟩

end ViveProofs.Renderer.Objects.Motion
