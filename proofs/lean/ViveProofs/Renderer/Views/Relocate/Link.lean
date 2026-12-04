-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Backing
import ViveProofs.Renderer.Copying.Allocations

/-! Passing the physical subrange addresses of one descriptor to the
    parsed ordered helper has the same effect on all live cells as
    the prefix of the array-based traversal. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open Renderer.Copying.Allocations (Walk Visit Mirror Placement)
open C.Copying.Ordered (Arguments)
variable {bases : Bases} {j : Job} {m : Heap} {base : Location} {w : UInt64} {k : Nat}

def arguments (j : Job) (bases : Bases) (count : Nat) : Arguments :=
  let addr := fun x => j.view.address bases + (j.low x count).toUInt64
  ⟨addr j.src,addr j.dst,count.toUInt64,1,j.down⟩

private abbrev origin := Renderer.Copying.Allocations.address
private abbrev pointer (j : Job) (bs : Bases) (x : UInt64) (count : Nat) := j.view.address bs + (j.low x count).toUInt64

private theorem sites (place : Placement bases m) (view : Covered j.view base m)
    (fit : j.fits w) (ok : k ≤ j.laps.toNat) (positive : 0 < k) :
    let a := origin bases base + j.low w k
    (pointer j bases w k).toNat = a ∧ 0 < a ∧ a+k ≤ 2^64 := by
  have fits := span fit ok
  have top := place.bounded (base.plus (j.low w k + k - 1)) (view.lives _ (by omega))
  rw [Renderer.Copying.Allocations.address_plus] at top
  have b : base.live m := by simpa [Location.plus] using view.lives 0 (by omega)
  have nonnull := place.nonnull base b
  have first : (j.view.address bases).toNat = origin bases base := by
    simpa [Descriptor.address,view.ptr] using place.exact b
  dsimp only
  unfold origin at *
  refine ⟨?_,by omega,by omega⟩
  rw [pointer,UInt64.toNat_add,first,UInt64.toNat_ofNat_of_lt' (show j.low w k < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem verified {addr size : UInt64} (eq : addr.toNat = x) (length_ : size.toNat = k)
    (nz : 0 < x) (end_ : x+k ≤ 2^64) : Core.ByteRanges.valid ⟨addr,size,mode⟩ := by
  rw [Core.ByteRanges.valid_iff]
  right
  change addr ≠ 0 ∧ addr.toNat + size.toNat ≤ 2^64
  refine ⟨?_,by rwa [eq,length_]⟩
  intro zero
  rw [zero] at eq
  change 0 = x at eq
  omega

theorem valid (place : Placement bases m) (view : Covered j.view base m)
    (space : Room j) (ok : k ≤ j.laps.toNat) (positive : 0 < k) :
    (arguments j bases k).region = j.region (origin bases base) k ∧ Renderer.Copying.Ordered.Fits (arguments j bases k) k := by
  obtain ⟨a,ap,b⟩ := sites place view space.src ok positive
  obtain ⟨c,cp,d⟩ := sites place view space.dst ok positive
  have count : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt' (show k < 2^64 by have := j.laps.toNat_lt; omega)
  constructor
  · show C.Copying.Ordered.Region.mk k.toUInt64.toNat (pointer j bases j.src k).toNat (pointer j bases j.dst k).toNat j.down = _
    rw [count,a,c]
    rfl
  · refine ⟨verified a count ap b,verified c count cp d,by change 0<1;decide,by change 1≤8;decide,?_⟩
    simpa [arguments] using count.symm

theorem walk (ptr : j.view.data = some base) (space : Room j) (total : k ≤ j.laps.toNat)
    (h : j.history m i = some snd_) (finish : i ≤ k) :
    Walk bases (j.region (origin bases base) k) 0 i m snd_.heap := by
  let r := j.region (origin bases base) k
  induction i generalizing snd_ with
  | zero => cases Option.some.inj h; exact .stop
  | succ i ih =>
    obtain ⟨s,has,step_⟩ := Option.bind_eq_some.mp h
    obtain ⟨x,read,tail⟩ := Option.bind_eq_some.mp step_
    obtain ⟨next,write,e⟩ := Option.bind_eq_some.mp tail
    cases Option.some.inj e
    have pos : ∀ z, j.view.at? z = some (base.plus z.toNat) := by intro z; simp [Descriptor.at?,ptr]
    have each : Visit bases r i s.heap next := by
      refine Visit.descriptors (pos _) (pos _) ?_ ?_ read write
      · rw [Renderer.Copying.Allocations.address_plus]
        exact (part space.src total (by omega)).symm
      · rw [Renderer.Copying.Allocations.address_plus]
        exact (part space.dst total (by omega)).symm
    exact (ih has (by omega)).append (by simpa only [Nat.zero_add] using each)

theorem linked (code : C.Copying.Ordered.Checked clang header) (space : Room j) (have_ : Covered j.view base m)
    (initial : Mirror bases m flat) (pos : 0 < k) (fit : k ≤ j.laps.toNat) :
    ∃ sample updated, j.history m k = some sample ∧
      C.Copying.Ordered.invoke header clang helpers (arguments j bases k) flat = some updated ∧
      Mirror bases sample.heap updated := by
  obtain ⟨s,samples,_⟩ := reached space have_ fit
  obtain ⟨region,pass⟩ := valid initial.toPlacement have_ space fit pos
  have line := walk (bases := bases) have_.ptr space fit samples (Nat.le_refl _)
  rw [←region] at line
  obtain ⟨next,packed,seen⟩ := line.ordered initial code pass rfl
  exact ⟨s,next,samples,packed,seen⟩

end ViveProofs.Renderer.Views.Relocate
