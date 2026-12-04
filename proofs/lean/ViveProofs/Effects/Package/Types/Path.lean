-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Types.Projection
import ViveProofs.Effects.Package.Path

/-! The normalized parameters of a forwarded callable are the
    terminal parameters with all explicitly bound labels removed. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package

inductive Walk (s : Scope) : Interface → String → Interface → String → List String → Prop where
  | here : Walk s m n m n []
  | step (absent : m.members[n]? = none) (ref : m.forwards[n]? = some d)
      (edge : Destination s m d r) (next : Walk s r.owner r.callee owner key_ names) :
      Walk s m n owner key_ (labels r ++ names)

theorem Walk.nonempty (w : Walk s m n o k names) (absent : m.members[n]? = none) (hit : o.members[k]? = some f) :
    Below s (o,k) (m,n) := by
  have steps : (o,k) = (m,n) ∨ Below s (o,k) (m,n) := by
    clear absent hit
    induction w with
    | here => exact .inl rfl
    | step skip src edge _ ih =>
      rcases ih with h|path
      · rw [h]; exact .inr (.single ⟨skip,_,_,src,edge,rfl⟩)
      · exact .inr (path.tail ⟨skip,_,_,src,edge,rfl⟩)
  rcases steps with eq|path
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    cases absent.symm.trans hit
  · exact path

structure Inherits (s : Scope) (m : Interface) (n : String) (out : Member)
    (owner : Interface) (k : String) (source : Member) (names : List String) : Prop where
  walk : Walk s m n owner k names
  known : Known s owner
  lookup : owner.members[k]? = some source
  public : out.public → source.public
  effects : out.effects = source.effects
  types : ∀ xs ret, Contract s owner source xs ret → Contract s m out (remaining names xs) ret

private theorem public_target (edge : Destination s m d r) (h : Resolves s r.owner r.callee target) : target.public := by
  cases h with
  | member hit => exact edge.public hit
  | alias _ _ _ _ from_ => exact from_.public

theorem Inherits.direct {n : String} (known : Known s m) (hit : m.members[n]? = some f) :
    Inherits s m n f m n f [] := ⟨.here,known,hit,id,rfl,by simp [remaining_empty]⟩

theorem Inherits.edge {n : String} (coh : Coherent s) (known : Known s m) (absent : m.members[n]? = none)
    (request : m.forwards[n]? = some d) (edge : Destination s m d r) (path : Resolves s r.owner r.callee target)
    (h : Inherits s r.owner r.callee target owner k src rest) (output : Projection s m d r target out) :
    Inherits s m n out owner k src (labels r ++ rest) := by
  refine ⟨.step absent request edge h.walk,h.known,h.lookup,fun _ => h.public (public_target edge path),
    output.effects.trans h.effects,?_⟩
  intro xs ret hdr
  rw [←remaining_append]
  exact projected output coh edge.known known (h.types _ _ hdr)

theorem contract (coh : Coherent s) (known : Known s m) (path : Resolves s m n out) :
    ∃ owner k src names, Inherits s m n out owner k src names := by
  induction path with
  | member hit => exact ⟨_,_,_,[],.direct known hit⟩
  | alias absent request edge route output ih =>
    obtain ⟨owner,key_,src,rest,h⟩ := ih edge.known
    exact ⟨owner,key_,src,_,h.edge coh known absent request edge route output⟩

theorem Inherits.normalized (route : Inherits s m n out owner k src names) (coh : Coherent s)
    (sig : Contract s owner src xs ret) :
    resolvedSignature s m out = .ok (physical (remaining names xs) ret src) := by
  have h := (route.types _ _ sig).actual coh
  simpa [physical,route.effects] using h

end ViveProofs.Effects.Package.Types
