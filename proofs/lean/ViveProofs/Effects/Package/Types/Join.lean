-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Types.Locations

/-! When both ends of a forwarding edge are admitted, a nominal
    reference resolves to its original defining declaration. This
    includes private types kept within their defining module. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package
open Consumer (local_type remote_type nominal primitive_local primitive_remote named_iff)
open Vive.Core.Result (bind_ok)

theorem Tables.spelling (ts : Tables s) (coh : Coherent s) (src : Known s here) (decl : RegisteredType s owner d)
    (ok : s.named here mode (Package.spelling s here owner d) = .ok ty) : nominal owner d = ty := by
  unfold Package.spelling at ok
  obtain ⟨simple,ordinary⟩ := (ts _ decl.known).2.read decl.stored
  by_cases own : owner.origin = here.origin
  · rw [if_pos own] at ok
    have hit := decl.known
    rw [Known,own,src] at hit
    cases Option.some.inj hit
    have one := Inference.Package.Workers.unqualified simple
    simp [named_iff,primitive_local one,ordinary,local_type one,decl.stored] at ok
    obtain ⟨_,_,⟨rfl,rfl⟩,answer⟩ := ok
    exact answer
  rw [if_neg own] at ok
  have target_ := retained_owner (here := here) coh decl.known
  have path := joined (q := reexportQualifier s here owner) simple.2
  have prim := primitive_remote (mode := mode) path target_
  simp only [ordinary,Bool.and_false,Bool.false_eq_true,↓reduceIte] at prim
  rcases named_iff.mp ok with has|⟨_,m,g,read,key_⟩
  · cases prim.symm.trans has
  obtain ⟨pick_,slot,_⟩ := (remote_type path (ts _ src).2.flat).mp read
  cases Except.ok.inj (target_.symm.trans pick_)
  cases Option.some.inj (decl.stored.symm.trans slot)
  exact key_

theorem Tables.reference (ts : Tables s) (coh : Coherent s) (src : Known s from_) (dst : Known s here)
    (written : Reference s here from_ n t) (first : s.named from_ mode n.text = .ok x)
    (last : s.named here mode t.text = .ok y) : x = y := by
  rcases written with ⟨_,_,has,rfl⟩ | ⟨no,owner,d,look,rfl⟩
  · have role := ts.intrinsic coh src has first
    obtain ⟨exists_,kind⟩ := has.in_scope coh src
    obtain ⟨_,move⟩ := rebound (here := here) exists_ kind
    exact Except.ok.inj ((move.named role).symm.trans last)
  have val := (lookup_iff coh).mpr look
  have dec := ts.located coh src val
  have reported : s.named from_ mode n.text = .ok (nominal owner d) := by
    simp [Scope.named,builtin_none.mpr no,val]
    rfl
  exact (Except.ok.inj (first.symm.trans reported)).trans (ts.spelling coh dst dec last)

theorem Tables.rebased (ts : Tables s) (coh : Coherent s) (src : Known s from_) (dst : Known s here)
    (written : Rebased s here from_ n t) (first : s.resolveTy from_ n mode = .ok x)
    (last : s.resolveTy here t mode = .ok y) : x = y := by
  cases written with
  | named w => exact ts.reference coh src dst w first last
  | host => exact Except.ok.inj (first.symm.trans last)
  | result a b =>
    unfold Scope.resolveTy at first last
    obtain ⟨_,v,first⟩ := bind_ok first
    obtain ⟨_,w,first⟩ := bind_ok first
    obtain ⟨_,v',last⟩ := bind_ok last
    obtain ⟨_,w',last⟩ := bind_ok last
    rw [ts.reference coh src dst a v v',ts.reference coh src dst b w w'] at first
    exact Except.ok.inj (first.symm.trans last)

end ViveProofs.Effects.Package.Types
