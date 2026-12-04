-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Representation.Needs

/-! The stored record and variant layouts are given by simple
    equations on their field layouts and owner counts. -/
namespace ViveProofs.Surface.Layout.Representation
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values Order

/-- A copyable record concatenates its fields. An owning record
    occupies one carrier and retains its full logical owner count. -/
def record (e : TypeEnv) (fs : Fields) : ValueLayout :=
  let owners := product e.ownerCount fs
  {width := if owners = 0 then product (slots e.layouts) fs else 1, owners, hasRecord := true}

/-- A variant stores one tag and the maximum payload width. Its
    maximum owner count and nested record flag range over all arms. -/
def variant (e : TypeEnv) (vs : Variants) : ValueLayout :=
  {width := 1 + largest (slots e.layouts) vs, owners := largest e.ownerCount vs,
    hasRecord := (vs.flatMap Prod.snd).any e.hasRecord}

def formula (e : TypeEnv) (n : String) :=
  match e.records[n]? with
  | some fs => some (record e fs)
  | none => (e.sums[n]?).map (variant e)

def Satisfies (e : TypeEnv) := ∀ k, e.layouts[k]? = formula e k

theorem formula_none : formula e k = none ↔ ¬Vertex e k := by
  unfold Vertex formula
  simp only [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?]
  cases e.records[k]? <;> cases e.sums[k]? <;> simp

theorem Satisfies.complete (h : Satisfies e) : Complete e := by
  intro k mem
  by_cases slot : k ∈ e.layouts
  · exact slot
  exact (formula_none.mp ((h k).symm.trans (Std.HashMap.getElem?_eq_none slot)) mem).elim

private theorem owners_record (fs : Fields) (get : Ty → Nat) :
    (#[fs.map Prod.snd]).foldl (fun prev arm => max prev (payload get arm)) 0 = product get fs := by
  simp [product,payload,Array.foldl_map']

private theorem owners_variant (vs : Variants) (get : Ty → Nat) :
    (vs.map Prod.snd).foldl (fun prev arm => max prev (payload get arm)) 0 = largest get vs := by
  unfold largest
  rw [Array.foldl_map]

theorem record_eq (have_ : Available e e.layouts k) (fresh : e.layouts[k]? = none)
    (rec_ : e.records[k]? = some fs) : measure e k = record e fs := by
  have kind : e.isRecord (.named k) = true := by
    simp [TypeEnv.isRecord,Std.HashMap.contains_eq_isSome_getElem?,rec_]
  unfold Values.measure
  simp only [record_members rec_,kind,↓reduceIte,Bool.true_or,Bool.true_and,product_width have_ fresh rec_]
  let count := (#[fs.map Prod.snd]).foldl (fun prev arm => max prev (payload e.ownerCount arm)) 0
  change ValueLayout.mk (if decide (count > 0) then 1 else product (slots e.layouts) fs) count true = _
  unfold count record
  rw [owners_record]
  cases product e.ownerCount fs <;> simp

theorem variant_eq (have_ : Available e e.layouts k) (fresh : e.layouts[k]? = none)
    (rec_ : e.records[k]? = none) (sum : e.sums[k]? = some vs) : measure e k = variant e vs := by
  have kind : e.isRecord (.named k) = false := by
    simp [TypeEnv.isRecord,Std.HashMap.contains_eq_isSome_getElem?,rec_]
  have arms : e.alternatives (.named k) = vs := by
    simp [TypeEnv.alternatives,Std.HashMap.getD_eq_getD_getElem?,sum]
  unfold Values.measure
  simp only [variant_members rec_ sum,kind,Bool.false_eq_true,if_false,Bool.false_or,Bool.false_and,
    variant_width have_ fresh rec_ sum,arms]
  change ValueLayout.mk _ ((vs.map Prod.snd).foldl (fun prev arm => max prev (payload e.ownerCount arm)) 0) _ = _
  rw [owners_variant]
  rfl

theorem measured (key : Vertex e k) (fresh : k ∉ e.layouts) (fields : Available e e.layouts k) :
    formula e k = some (measure e k) := by
  have no := Std.HashMap.getElem?_eq_none fresh
  unfold formula
  cases shape : e.records[k]? with
  | some fs => rw [record_eq fields no shape]
  | none =>
    cases sum : e.sums[k]? with
    | some vs => simp [variant_eq fields no shape sum]
    | none => simp [Vertex,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,shape,sum] at key

end ViveProofs.Surface.Layout.Representation
