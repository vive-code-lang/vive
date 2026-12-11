-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Positions.Fields

/-! Tags are zero-based declaration ordinals. The first payload field
    starts after the tag, and the arm width is the sum of its fields. -/
namespace ViveProofs.Surface.Layout.Positions
open Vive.Surface Vive.Surface.Layout

def numbered (xs : Array Ty) := xs.mapIdx fun n t => (toString n,t)

theorem unnumber (xs) : (numbered xs).map Prod.snd = xs := by
  apply Array.ext (by simp [numbered])
  intro i a b
  simp [numbered]

theorem numbered_width (e : TypeEnv) (xs) : product e.width (numbered xs) = payload e.width xs := by
  have asProduct (fs : Fields) : payload e.width (fs.map Prod.snd) = product e.width fs := by
    unfold payload product
    rw [Array.foldl_map]
  rw [←asProduct,unnumber]

def branch (e : TypeEnv) (ord : Nat) (v : String × Array Ty) : Arm :=
  ⟨v.1,ord,fieldsAt e 1 (numbered v.2),payload e.width v.2⟩

theorem arms_eq (e t) : arms e t = (e.alternatives t).mapIdx (branch e) := by
  unfold arms caseLayouts
  congr 1
  funext i v
  let fs := fieldsAt e 1 (numbered v.2)
  change Arm.mk v.1 i fs (fs.foldl (fun n f => n + f.width) 0) = branch e i v
  rw [show fs.foldl (fun n f => n + f.width) 0 = payload e.width v.2 from (fields_sum e 1 _).trans (numbered_width e _)]
  rfl

theorem arm_at (e t) (i : Nat) :
    (arms e t)[i]? = (e.alternatives t)[i]?.map (branch e i) := by
  rw [arms_eq,Array.getElem?_mapIdx]

/-- Laying out a single case preserves its first matching ordinal and payload positions. -/
theorem find_arm (e : TypeEnv) (t : Ty) (tag : String) :
    arm? e t tag = (arms e t).find? (·.tag == tag) := by
  let xs := e.alternatives t
  change (xs.findFinIdx? (·.1 == tag) >>= fun i => some (caseLayout e i xs[i])) =
    (xs.mapIdx (caseLayout e)).find? (·.tag == tag)
  symm
  cases h : xs.findFinIdx? (·.1 == tag) with
  | none =>
    apply Array.find?_eq_none.mpr
    intro a mem
    obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp mem
    rw [Array.getElem_mapIdx]
    exact Array.findFinIdx?_eq_none_iff.mp h _ (Array.getElem_mem _)
  | some i =>
    apply Array.find?_eq_some_iff_getElem.mpr
    obtain ⟨hit,earlier⟩ := Array.findFinIdx?_eq_some_iff.mp h
    refine ⟨hit,i.val,by simp,?_,?_⟩
    · simp [Array.getElem_mapIdx]
    · intro j hj
      rw [Array.getElem_mapIdx]
      have miss := earlier ⟨j,Nat.lt_trans hj i.isLt⟩ hj
      simpa [caseLayout] using miss

theorem arm_field {v : String × Array Ty} {n : Nat} (hit : v.2[n]? = some t) :
    (branch e i v).fields[n]? = some (field e (1 + weight e ((numbered v.2).toList.take n)) (toString n,t)) := by
  change (fieldsAt e 1 _)[n]? = _
  rw [field_at,numbered,Array.getElem?_mapIdx,hit]
  rfl

theorem branch_bounds (h : f ∈ (branch e ord v).fields) :
    0 < f.offset ∧ f.offset + f.width ≤ 1 + (branch e ord v).width := by
  change f ∈ fieldsAt e 1 (numbered v.2) at h
  rw [←Array.mem_toList,fields] at h
  have bound := bounds h
  rw [←product_spec,numbered_width] at bound
  exact bound

theorem branch_separated (e ord v) :
    (branch e ord v).fields.toList.Pairwise (fun x y => x.offset+x.width ≤ y.offset) := by
  change (fieldsAt e 1 _).toList.Pairwise _
  rw [fields]
  exact separated ..

private theorem widths (e t) : (arms e t).map Arm.width = (e.alternatives t).map (fun p => payload e.width p.2) := by
  rw [arms_eq]
  apply Array.ext (by simp)
  intro i a b
  simp [branch]

theorem maximum (e ty) : (arms e ty).foldl (fun n a => max n a.width) 0 = largest e.width (e.alternatives ty) := by
  have lhs : ((arms e ty).map Arm.width).foldl max 0 = (arms e ty).foldl (fun n a => max n a.width) 0 := Array.foldl_map
  rw [←lhs,widths,Array.foldl_map]
  rfl

theorem tagged_width (h : Representation.Certified e) (kind : e.isOutcome t) :
    e.width t = 1 + (arms e t).foldl (fun n a => max n a.width) 0 := by
  rw [maximum]
  cases t with
  | result a b => simpa [largest,payload,TypeEnv.alternatives] using (h.result a b).1
  | named k =>
    cases vs : e.sums[k]? with
    | none => simp [TypeEnv.isOutcome,Std.HashMap.contains_eq_isSome_getElem?,vs] at kind
    | some xs =>
      simpa [TypeEnv.alternatives,Std.HashMap.getD_eq_getD_getElem?,vs] using (h.variant vs).1
  | _ => cases kind

end ViveProofs.Surface.Layout.Positions
