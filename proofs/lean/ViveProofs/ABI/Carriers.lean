-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.HostABI
import ViveProofs.Cost.NativeLayout.Snapshot
import ViveProofs.Packages.Enumeration

/-! Preparing a host signature classifies its private carriers. A frame
    uses that classification to clear and restore each transferred slot. -/
namespace ViveProofs.ABI

open Vive.Core Native.HostABI

private theorem take_snapshot (yes : Snapshot.take l d s i) : Snapshot.type? l s = some s.ty := by
  simp only [Snapshot.take, Snapshot.privateInput, Snapshot.hasValueInput, Bool.and_eq_true,
    Bool.not_eq_true] at yes
  obtain ⟨⟨⟨_,shape⟩,private_⟩,_⟩ := yes
  change (do guard (s.ty.referent matches .named .. | .array ..);pure s.ty.referent : Option Ty).filter
    (!l.isPublicObject ·) = some s.ty
  cases h : s.ty <;> simp_all [Ty.referent,guard]

private theorem prepared_owners (ok : Arguments.prepare graph layout d placement form reborrow = .ok a) :
    ∃ opaqueElems : List Ty,
      let hidden := Std.HashSet.ofList (opaqueElems.map Ty.buf)
      let args := d.args.zipIdx
      let exposed := if hidden.isEmpty then args else args.filter fun (s,_) => !hidden.contains s.ty.referent
      a.snapshots = (exposed.filterMap fun (s,_) => Snapshot.type? layout s).eraseDups ∧
        a.owned = Std.HashSet.ofList (Foreign.ownerRoots graph.records a.snapshots) := by
  unfold Arguments.prepare at ok
  repeat' obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases ok
  exact ⟨_,rfl,rfl⟩

private theorem prepared_snapshot (ok : Arguments.prepare graph layout d placement form reborrow = .ok a)
    (member : (s,i) ∈ d.args.zipIdx) (found : Snapshot.type? layout s = some t) :
    (!a.owned.contains t) = Foreign.admitsSnapshot graph.records t := by
  obtain ⟨elems,roots,owners⟩ := prepared_owners ok
  let hidden := Std.HashSet.ofList (elems.map Ty.buf)
  have visible : hidden.contains s.ty.referent = false := by
    cases h : hidden.contains s.ty.referent
    · rfl
    · dsimp only [hidden] at h
      rw [Std.HashSet.contains_ofList,List.contains_iff_mem] at h
      obtain ⟨u,_,eq⟩ := List.mem_map.mp h
      change (do guard (s.ty.referent matches .named .. | .array ..);pure s.ty.referent : Option Ty).filter
        (!layout.isPublicObject ·) = some t at found
      simp [← eq,guard,failure] at found
  have present : t ∈ a.snapshots := by
    rw [roots,Vive.mem_eraseDups,List.mem_filterMap]
    refine ⟨(s,i),?_,found⟩
    split
    · exact member
    · exact List.mem_filter.mpr ⟨member,by change (!hidden.contains s.ty.referent) = true; rw [visible]; rfl⟩
  rw [owners,Cost.NativeLayout.ownerRoots_eq,Std.HashSet.contains_ofList]
  apply Bool.eq_iff_iff.mpr
  simp [List.contains_iff_mem,present]

/-- Frames prepared with the shared owner set perform the same transfers,
    fault cleanup and restoration as per-type checks. -/
theorem frameBinding_prepared (m : Native.Module) (part : BoundPart)
    (ok : Arguments.prepare m.graph m.layout d placement form reborrow = .ok a) :
    frameBinding m d part (!a.owned.contains ·) = frameBinding m d part := by
  let copy := fun t => !a.owned.contains t
  let oracle := Foreign.admitsSnapshot m.graph.records
  let retire (test : Ty → Bool) := frameBinding.retire m test
  have retired : d.args.zipIdx.filterMap (retire copy) = d.args.zipIdx.filterMap (retire oracle) := by
    apply Packages.filterMap_agree
    rintro ⟨s,i⟩ member
    cases h : Snapshot.type? m.layout s with
    | none => simp [retire,frameBinding.retire,h]
    | some t =>
      have same : copy t = oracle t := prepared_snapshot ok member h
      simp [retire,frameBinding.retire,h,same]
  let taking := if part == .dispatch then [] else d.args.zipIdx.filter fun (s,i) => Snapshot.take m.layout d s i
  have taken : taking.partition (copy ·.1.ty) = taking.partition (oracle ·.1.ty) := by
    have same : ∀ p ∈ taking, copy p.1.ty = oracle p.1.ty := by
      rintro ⟨s,i⟩ member
      unfold taking at member
      split at member
      · simp at member
      · obtain ⟨here,yes⟩ := List.mem_filter.mp member
        exact prepared_snapshot ok here (take_snapshot yes)
    rw [List.partition_eq_filter_filter,List.partition_eq_filter_filter]
    congr 1
    · exact List.filter_congr same
    · exact List.filter_congr fun p h => congrArg Bool.not (same p h)
  dsimp only [retire,copy,oracle,taking] at retired taken
  unfold frameBinding
  dsimp only
  rw [retired,taken]

end ViveProofs.ABI
