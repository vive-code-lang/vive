-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Order.Acyclic

/-! At a queue visit, all aggregate leaves of every field are cached.
    The uncached width of the parent expands one declared level. -/
namespace ViveProofs.Surface.Layout.Representation
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values Order

def Uses (t : Ty) (name : String) := Ty.named name ∈ leaves t

@[simp] theorem uses_name : Uses (.named x) k ↔ k = x := by simp [Uses,leaves]
@[simp] theorem uses_result : Uses (.result a b) k ↔ Uses a k ∨ Uses b k := by simp [Uses,leaves]

theorem ready_iff (t : Ty) : Ready e t ↔ ∀ k, Uses t k → Covered e k := by
  induction t with
  | result a b p q =>
    rw [Ready,p,q]
    simp only [uses_result]
    constructor
    · rintro ⟨left,right⟩ k ref; exact ref.elim (left k) (right k)
    · exact fun both => ⟨fun k l => both k (.inl l),fun k r => both k (.inr r)⟩
  | _ => simp [Ready,Uses,leaves]

def Member (e : TypeEnv) (k : String) (t : Ty) := t ∈ members e (.named k)

theorem depends (member : Member e parent t) (use_ : Uses t n) (key : Vertex e n) :
    Dependency e n parent := by
  have one : Ty.named n ∈ children e parent := Array.mem_flatMap.mpr ⟨_,member,use_⟩
  have sel : aggregate e (.named n) := by
    simpa [Vertex,aggregate,TypeEnv.isRecord,TypeEnv.isOutcome,Std.HashMap.mem_iff_contains] using key
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨Array.mem_toList.mpr one,sel⟩,rfl⟩

def Available (e : TypeEnv) (ls : LayoutTable) (name : String) := ∀ k, Dependency e k name → k ∈ ls

theorem Available.ready (have_ : Available e e.layouts k) (m : Member e k t) : Ready e t :=
  (ready_iff t).mpr fun _ how vertex => have_ _ (depends m how vertex)

theorem record_members (rec_ : e.records[k]? = some fs) : members e (.named k) = fs.map Prod.snd := by
  simp [members, TypeEnv.isRecord,TypeEnv.fields,Std.HashMap.getD_eq_getD_getElem?,
    Std.HashMap.contains_eq_isSome_getElem?,rec_]

theorem variant_members (rec_ : e.records[k]? = none) (sum : e.sums[k]? = some vs) :
    members e (.named k) = vs.flatMap Prod.snd := by
  simp [members, TypeEnv.isRecord,TypeEnv.alternatives,Std.HashMap.getD_eq_getD_getElem?,
    Std.HashMap.contains_eq_isSome_getElem?,rec_,sum]

theorem product_width (have_ : Available e e.layouts k) (fresh : e.layouts[k]? = none)
    (rec_ : e.records[k]? = some fs) : e.width (.named k) = product (slots e.layouts) fs := by
  apply Measure.width (Measure.product fresh rec_ _ ?_)
  intro field mem
  apply Ready.measure
  apply have_.ready
  rw [Member,record_members rec_]
  exact Array.mem_map.mpr ⟨field,mem,rfl⟩

theorem variant_width (have_ : Available e e.layouts k) (fresh : e.layouts[k]? = none)
    (rec_ : e.records[k]? = none) (sum : e.sums[k]? = some vs) :
    e.width (.named k) = 1 + largest (slots e.layouts) vs := by
  apply Measure.width (Measure.variant fresh rec_ sum _ ?_)
  intro arm mem t hit
  apply Ready.measure
  apply have_.ready
  rw [Member,variant_members rec_ sum]
  exact Array.mem_flatMap.mpr ⟨arm,mem,hit⟩

end ViveProofs.Surface.Layout.Representation
