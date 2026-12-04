-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Projection.Effect
import ViveProofs.Renderer.Low.Storage
import ViveProofs.Renderer.Views.ByteSteps

/-! A descriptor survives projection, and a projected word is no
    larger than its logical value. Every established extent and
    store-width bound therefore holds in the projected frame. -/
namespace ViveProofs.Renderer.Views.Projection
open Vive Core Native Reference
open C.Views (Vars)
open ViewC.Projection
open WordDemand (narrow project projectCell stored)
variable {s : Reference.Slots} {c : C.Views.Slots} {m : Memory} {vars : Vars}

private theorem bytes (hit : readByteView (represented vars s) i = .ok v) : readByteView s i = .ok v := by
  cases loc : s[i]? with
  | none => simp [readByteView,liveAt,represented,project,loc,bind,Except.bind,throw,MonadExceptOf.throw] at hit
  | some arg =>
    cases arg with
    | none => simp [readByteView,liveAt,represented,project,loc,projectCell,bind,Except.bind,throw,MonadExceptOf.throw] at hit
    | some value =>
      cases value <;> simp [readByteView,liveAt,represented,project,loc,projectCell,bind,pure,Except.bind,Except.pure,throw,MonadExceptOf.throw] at hit ⊢
      exact hit

theorem positioned (pos : Positioned s op) : Positioned (represented vars s) op := by
  intro i idx width v x addr view_ count
  obtain ⟨n,read,rfl⟩ := Low.original count
  exact Nat.le_trans (Nat.add_le_add_right (Low.smaller ..) width) (pos addr (bytes view_) read)

theorem bounded (fit : Narrow s op) : Narrow (represented vars s) op := by
  unfold Narrow at fit ⊢
  split
  · intro v take
    obtain ⟨n,read,rfl⟩ := Low.original take
    have h := UInt64.le_iff_toNat_le.mp (fit read)
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Low.smaller ..) h)
  · trivial

end ViveProofs.Renderer.Views.Projection
