-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.Frame
import ViveProofs.Renderer.Peeling.Transfer

/-! Only arguments passed by pointer participate in separation.
    Each such argument can be traced back to exactly one physical
    object. A direct value load can occur repeatedly. -/
namespace ViveProofs.Renderer.Shared
open Vive.C.Scalar Vive.C.Scalar.Shared
variable {site : Invocation} {addr : Address} {i j k : Nat} {params : List Variable} {heap : Store}

abbrev Distinct (f : Frame) := ∀ {i j}, f.slot i = f.slot j → i = j
abbrev Bounded (size : Nat) (s : Store) := ∀ i, size ≤ i → s i = none

theorem borrowed_iff : borrowed site addr i = some k ↔
    ∃ h : i < site.args.length, site.args[i].pointer ∧ addr site.args[i].place = k := by
  by_cases pos : i < site.args.length
  · simp [borrowed,pos]
  · simp [borrowed,pos,List.getElem?_eq_none (Nat.le_of_not_gt pos)]

theorem physical (f : Frame) : borrowed site (f.resolve addr) i = (borrowed site addr i).map f.slot := by
  simp only [borrowed]
  cases site.args[i]? with
  | none => rfl
  | some arg => cases h : arg.pointer <;> simp [h,Frame.resolve]

theorem separate_iff (sep : Distinct f) : site.separate (f.resolve addr) ↔ site.separate addr := by
  simp only [Invocation.separate,List.Nodup,List.pairwise_map]
  exact ⟨fun h => h.imp (fun ne eq => ne (congrArg f.slot eq)), fun h => h.imp (fun ne eq => ne (sep eq))⟩

theorem converted (f : Frame) :
    site.transferred params (f.resolve addr) heap = site.transferred params addr (f.view heap) := rfl

theorem accepts_iff (sep : Distinct f) :
    site.accepts params (f.resolve addr) heap ↔ site.accepts params addr (f.view heap) := by
  simp only [Invocation.accepts,converted,separate_iff sep]

private theorem pairs (sep : site.separate addr) :
    site.args.Pairwise fun x y => x.pointer → y.pointer → addr x.place ≠ addr y.place := by
  apply List.pairwise_filter.mp
  simpa using List.pairwise_map.mp sep

theorem referent_iff (sep : site.separate addr) : site.referent addr k = some i ↔ borrowed site addr i = some k := by
  unfold Invocation.referent
  rw [List.findIdx?_eq_some_iff_getElem,borrowed_iff]
  simp only [Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨pos,h,_⟩
    exact ⟨pos,h⟩
  · rintro ⟨pos,ptr,loc⟩
    refine ⟨pos,⟨ptr,loc⟩,?_⟩
    intro j earlier
    have diff := List.pairwise_iff_getElem.mp (pairs sep) j i (Nat.lt_trans earlier pos) pos earlier
    cases h : site.args[j].pointer
    · simp
    · simp [←loc,diff h ptr]

theorem points_to (accept : site.accepts params addr heap) (ptr : borrowed site addr i = some k) :
    i < params.length ∧ ∃ c, site.transferred params addr heap i = some c ∧ heap k = some c := by
  obtain ⟨arg,pointer,place⟩ := borrowed_iff.mp ptr
  have inside : i < params.length := by rw [←accept.2.1]; exact arg
  obtain ⟨c,pass_⟩ := Option.isSome_iff_exists.mp (accept.2.2 i (List.mem_range.mpr inside))
  refine ⟨inside,c,pass_,?_⟩
  have slot : site.args[i].pass params[i] addr heap = some c := by simpa [Invocation.transferred,arg,inside] using pass_
  rw [←place]
  exact (Peeling.passed slot).2 pointer

theorem earlier (bound : Bounded n heap) (found : heap k = some c) : k < n := by
  by_cases eq : k < n
  · exact eq
  rw [bound k (Nat.le_of_not_gt eq)] at found
  cases found

end ViveProofs.Renderer.Shared
