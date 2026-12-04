-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Region.Ordered.Binding
import ViveProofs.Renderer.Views.Region.Matrix.Semantics

/-!
The row output guard already spans every element that the ordered postlude accesses. Both compressed shape checks together admit exactly the matrix problem's natural range.
-/

namespace ViveProofs.Renderer.Views.Region.Ordered

open Vive Core Reference
open C.Views.Region (Args bytes layout width)
open C.Views.Region.Matrix (Kernel sizes)
open C.Views.Region.Ordered (Final Finish Runs admits element)
open Native.ViewC.Region.Matrix (recipe)
open Native.ViewC.Region.Ordered (tail)
open Reference.Ambient.Region.Ordered (write fold run)
open IEEE.Ambient (bits wordBits)
open Interleaving (Confined)
open Matrix (Buffers)
variable {k : Kernel} {args : Args} {views : Nat → ByteView} {m : Memory} {big : Bool} {i : UInt64}
variable {host : IEEE.Ambient.Formula.Host σ} {st last : σ} {out : Memory}
variable (ok : C.Views.Region.Matrix.valid k) (active : k.admits args) (mem : Buffers args views m)

abbrev input (args : Args) (views : Nat → ByteView) (m : Memory) := Matrix.input args views m 0

include ok in
theorem guard_ : admits k args ↔ k.admits args := by
  rw [admits,Bool.and_eq_true]
  refine ⟨And.left,fun rows => ⟨rows,?_⟩⟩
  unfold C.Views.Region.Ordered.finalGuard
  dsimp only
  split
  · rename_i enter
    have count := UInt64.lt_iff_toNat_lt.mp enter
    have pos := Matrix.size_pos k.p
    have fit := ((Matrix.accepted ok).mp rows).2
    change (args.values 2).toNat * (bytes k.p).toUInt64.toNat ≤ (args.views 1).len.toNat at fit
    have n := Nat.mul_le_mul_right (bytes k.p).toUInt64.toNat (show 1 ≤ (args.values 2).toNat by omega)
    have set_ := (check_iff (start := 1) pos).mpr (.inr fit)
    have bound : (bytes k.p).toUInt64 ≤ (args.views 1).len := by
      rw [UInt64.le_iff_toNat_le]
      simpa only [Nat.one_mul] using Nat.le_trans n fit
    have nonneg : ¬ (args.views 1).len < 0 := by rw [UInt64.lt_iff_toNat_lt];simp
    simp [set_,UInt64.not_lt.mpr bound,nonneg]
  · rfl

include ok mem in
theorem exact_guard : admits k args ↔ (Matrix.problem k (args.values 3) views).fits (args.values 2).toNat :=
  (guard_ ok).trans (Matrix.fits ok mem)

include ok active mem

theorem ready (f : Final) : Reference.Ambient.Region.Ordered.Ready (tail k f) (recipe k) (input args views m) := by
  refine ⟨Matrix.ready ok active mem 0,?_⟩
  intro m' i lt
  have room := (Matrix.writable ok active mem lt).2
  have lim := UInt64.toNat_lt (args.views 1).len
  rw [mem.dest.length] at lim
  have w := UInt64.toNat_lt (bytes k.p).toUInt64
  rw [(size _).1] at w
  simp only [Reference.Ambient.Region.Lane.fits,Reference.Ambient.Region.Lane.word,Reference.Ambient.Region.Lane.point,
    Reference.Ambient.Region.Ordered.Tail.lane,tail,recipe,field,input,Matrix.input]
  exact ⟨w,by omega,room,representation _ _ _ _ _⟩

theorem sample (enter : i < args.values 2) : element k ⟨some big,true⟩ args i =
    some (Reference.Ambient.Region.Ordered.term (recipe k) (input args views m) i.toNat) := by
  unfold element
  rw [sampled mem.heap mem.dest mem.writable (Matrix.writable ok active mem enter).2]
  simp [Reference.Ambient.Region.Ordered.term,recipe,Matrix.input,input,field]

omit ok active mem in
theorem nonempty (enter : i < args.values 2) : 0 < args.values 2 := by
  rw [UInt64.lt_iff_toNat_lt] at enter ⊢; simp;omega

theorem start (enter : i < args.values 2) : element k ⟨some big,true⟩ args 0 =
    some ((views 1).wordAt m 0 (layout k.p k.outputBig)) := by
  rw [sample ok active mem (nonempty enter)]
  simp [Reference.Ambient.Region.Ordered.term,recipe,Matrix.input,input]

theorem store (enter : i < args.values 2) (v : IEEE.Raw k.p) :
    let next := write (recipe k) (input args views m) v
    k.store ⟨some big,true⟩ args 0 v = some next.regions ∧ Confined (Interleaving.covers (views 1)) m next := by
  have h := Matrix.wrote (big := big) ok active mem (nonempty enter) v
  simpa [write,input,Matrix.input,Reference.Ambient.Region.Matrix.Map.write,Reference.Ambient.Region.Matrix.Map.offset] using h

end ViveProofs.Renderer.Views.Region.Ordered
