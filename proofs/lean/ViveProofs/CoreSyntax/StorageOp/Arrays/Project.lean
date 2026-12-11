-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Arrays.Views
import ViveProofs.CoreSyntax.StorageOp.Guards
import Vive.Core.Check.Resolve.Arrays

/-! Resolve a view projection using the parent's element type
    and the destination's access mode and requested element. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (resolveArrayOp)
open SystemOp (word_iff)
open Header (bind_iff)

private theorem target_iff (t : Ty) (write : Bool) (next : Option Ty → Result Op) :
    (do
      let elem ← match t with
        | .view _ child => pure (some child)
        | .bytes | .mutbytes | .packedBytes .. => pure none
        | _ => throw "expected a typed view or byte window destination"
      if t.isExclusiveView && !write then throw "view.project requires a mutable parent for a mutable projection"
      next elem) = .ok op ↔ ∃ elem, Target t write elem ∧ next elem = .ok op := by
  cases t <;> cases write <;> simp [Target,Ty.isExclusiveView,bind,Except.bind,throw,pure,Except.pure]
  all_goals rename_i w t; cases w <;> simp

theorem project_iff : resolveArrayOp p s ("view.project"::a::b::n::labels) = .ok op ↔
    Project p.records s a b n labels op := by
  constructor
  · intro h
    obtain ⟨j,parent,more⟩ := bind_iff.mp h
    split at more <;> try contradiction
    rename_i w t ty
    obtain ⟨k,_,more⟩ := bind_iff.mp more
    obtain ⟨goal,permit,more⟩ := (target_iff (s.slot k).ty w _).mp more
    obtain ⟨i,dst,more⟩ := bind_iff.mp more
    obtain ⟨pr,member,more⟩ := bind_iff.mp more
    obtain ⟨x,which,eq⟩ := bind_iff.mp more
    exact ⟨i,j,w,t,_,goal,pr,x,⟨parent,ty⟩,loan_iff.mp dst,permit,Object.derive member,word_iff.mp which,
      Except.ok.inj eq⟩
  · rintro ⟨i,j,w,t,_,goal,pr,x,⟨parent,ty⟩,loan,permit,member,which,rfl⟩
    refine bind_iff.mpr ⟨j,parent,?_⟩
    rw [ty]
    refine bind_iff.mpr ⟨i,loan.1.1,?_⟩
    dsimp only
    rw [loan.1.2]
    refine (target_iff _ w _).mpr ⟨goal,permit,?_⟩
    exact bind_iff.mpr ⟨i,loan_iff.mpr loan,bind_iff.mpr ⟨pr,Object.generate member,
      bind_iff.mpr ⟨x,word_iff.mpr which,rfl⟩⟩⟩

end ViveProofs.CoreSyntax.StorageOp.Arrays
