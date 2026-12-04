-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Types.Installed
import ViveProofs.Effects.Package.Types.Join
import ViveProofs.Effects.Package.Types.Path

/-! All intermediate names in a checked registry resolve. This
    supplies each projected parameter's interpretation and keeps
    its label, mode and nominal identity along the entire path. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package

theorem Recorded.forward (src : Recorded s r.owner p x) (arg : Argument s m r p q)
    (ts : Tables s) (coh : Coherent s) (sender : Known s r.owner) (dst : Known s m)
    (out : Headers.Parameter s m q input) : Recorded s m q x := by
  obtain ⟨t,move,rfl⟩ := arg
  have hit : s.resolveTy m t p.mode = .ok input.2 := out.2
  exact ⟨src.label,src.mode,by rw [ts.rebased coh sender dst move src.resolve hit]; exact hit⟩

theorem Signature.forward (src : Signature s r.owner target xs ret) (proj : Projection s m d r target out)
    (ts : Tables s) (coh : Coherent s) (sender : Known s r.owner) (dst : Known s m) (hdr : Headers.Header s m out sig) :
    Signature s m out (remaining (labels r) xs) ret := by
  have same := ts.rebased coh sender dst proj.result src.result hdr.result
  have sel := filtered (r := r) src.inputs (fun _ _ pos => pos.label)
  refine ⟨⟨proj.arguments.1.symm.trans sel.1,?_⟩,same.symm ▸ hdr.result⟩
  intro i a b
  have old : i < (available r target).size := sel.1.symm ▸ b
  exact (sel.2 i old b).forward (proj.arguments.2 i old a) ts coh sender dst (hdr.parameters.2 i a (hdr.parameters.1 ▸ a))

structure Normalized (s : Scope) (m : Interface) (n : String) (f : Member) (owner : Interface) (k : String)
    (source : Member) (names : List String) (xs : Array Input) (ret : Ty) : Prop where
  route : Inherits s m n f owner k source names
  terminal : Signature s owner source xs ret
  emitted : Signature s m f (remaining names xs) ret

theorem Normalized.final (h : Normalized s m n f o k src names xs ret) :
    resolvedSignature s m f = .ok (physical (remaining names xs) ret src) := by
  simpa [physical,h.route.effects] using h.emitted.actual

theorem normalize (ts : Tables s) (coh : Coherent s) (known : Known s m) (checked : Installed s env)
    (path : Resolves s m n f) : ∃ o k src names xs ret, Normalized s m n f o k src names xs ret := by
  induction path with
  | member hit =>
    obtain ⟨sig,good,_⟩ := checked _ known _ _ (.member hit)
    obtain ⟨xs,typed⟩ := signature good
    exact ⟨_,_,_,[],xs,sig.result,.direct known hit,typed,by rwa [remaining_empty]⟩
  | alias absent decl edge route proj ih =>
    obtain ⟨_,check,_⟩ := checked _ known _ _ (.alias absent decl edge route proj)
    obtain ⟨o,k,src,names,xs,ret,h⟩ := ih edge.known
    refine ⟨o,k,src,_,xs,ret,h.route.edge coh known absent decl edge route proj,h.terminal,?_⟩
    rw [←remaining_append]
    exact h.emitted.forward proj ts coh edge.known known (Headers.resolved_iff.mp check)

end ViveProofs.Effects.Package.Types
