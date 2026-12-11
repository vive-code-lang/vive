-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Layout
import ViveProofs.Surface.Layout.Representation.Metrics

/-! Stored field positions concatenate their declared widths.
    Position zero begins a record and position one follows an arm tag. -/
namespace ViveProofs.Surface.Layout.Positions
open Vive.Surface Vive.Surface.Layout

abbrev Spec := String × Ty

def field (e : TypeEnv) (start : Nat) (f : Spec) : Field := ⟨f.1,f.2,start,e.width f.2⟩

def weight (e : TypeEnv) : List Spec → Nat
  | [] => 0
  | f :: fs => e.width f.2 + weight e fs

def placed (e : TypeEnv) (offset : Nat) : List Spec → List Field
  | [] => []
  | f :: fs => field e offset f :: placed e (offset+e.width f.2) fs

private def step (e : TypeEnv) (p : MProd Nat (Array Field)) (v : Spec) : MProd Nat (Array Field) :=
  ⟨p.1 + e.width v.2, p.2.push (field e p.1 v)⟩

private theorem fold (e) (fs : List Spec) (p : MProd Nat (Array Field)) :
    (fs.foldl (step e) p).2.toList = p.2.toList ++ placed e p.1 fs := by
  induction fs generalizing p with
  | nil => simp [placed]
  | cons x xs ih => rw [List.foldl_cons,ih];simp [step,placed]

theorem fields (e) (start) (fs : Fields) : (fieldsAt e start fs).toList = placed e start fs.toList := by
  simp only [fieldsAt,Array.forIn_pure_yield_eq_foldl,Id.run,pure_bind,←Array.foldl_toList]
  exact fold e fs.toList ⟨start,#[]⟩

theorem placed_size (start fs) : (placed e start fs).length = fs.length := by
  induction fs generalizing start with
  | nil => rfl
  | cons _ _ ih => simp [placed,ih]

theorem at_index (start fs) (i : Nat) :
    (placed e start fs)[i]? = fs[i]?.map (field e (start + weight e (fs.take i))) := by
  induction fs generalizing start i with
  | nil => simp [placed]
  | cons h t ih => cases i <;> simp [placed,weight,ih,Nat.add_assoc]

theorem fields_size (e start fs) : (fieldsAt e start fs).size = fs.size := by
  change (fieldsAt e start fs).toList.length = fs.toList.length
  rw [fields,placed_size]

theorem field_at (e start fs) (i : Nat) :
    (fieldsAt e start fs)[i]? = fs[i]?.map (field e (start + weight e (fs.toList.take i))) := by
  rw [←Array.getElem?_toList,fields,at_index,Array.getElem?_toList]

theorem record_at (e t) (i : Nat) :
    (recordFields e t)[i]? = (e.fields t)[i]?.map (field e (weight e ((e.fields t).toList.take i))) := by
  change (fieldsAt e 0 (e.fields t))[i]? = _
  rw [field_at,Nat.zero_add]

/-- A direct field read selects exactly the interval built by the complete record layout. -/
theorem find_record_field (e : TypeEnv) (ty : Ty) (name : String) :
    recordField? e ty name = (recordFields e ty).find? (·.name == name) := by
  rw [←Array.find?_toList,recordFields,fields]
  simp only [recordField?,Id.run,pure_bind]
  generalize e.fields ty = specs
  obtain ⟨xs⟩ := specs
  rw [List.forIn_toArray]
  generalize 0 = offset
  induction xs generalizing offset with
  | nil => rfl
  | cons f fs ih =>
    rw [List.forIn_cons,placed,List.find?_cons]
    cases hit : f.1 == name <;> simp only [field,hit]
    · exact ih _
    · rfl

theorem bounds (hit : f ∈ placed e start fs) :
    start ≤ f.offset ∧ f.offset+f.width ≤ start+weight e fs := by
  induction fs generalizing start with
  | nil => cases hit
  | cons v vs ih =>
    rcases List.mem_cons.mp hit with rfl|next
    · simp [field,weight]
    · obtain ⟨first,last⟩ := ih next
      rw [weight]
      omega

theorem separated (e start fs) :
    (placed e start fs).Pairwise (fun x y => x.offset+x.width ≤ y.offset) := by
  induction fs generalizing start with
  | nil => exact .nil
  | cons x _ ih => exact .cons (fun _ hit => (bounds hit).1) (ih _)

private theorem product_list (e) (fs : List Spec) (acc : Nat) :
    fs.foldl (fun n f => n + e.width f.2) acc = acc + weight e fs := by
  induction fs generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp [List.foldl_cons,ih,weight,Nat.add_assoc]

theorem product_spec (e fs) : product e.width fs = weight e fs.toList := by
  rw [product,←Array.foldl_toList,product_list,Nat.zero_add]

private theorem placed_list (e) (fs : List Spec) (start acc : Nat) :
    (placed e start fs).foldl (fun n f => n + f.width) acc = acc + weight e fs := by
  induction fs generalizing acc start with
  | nil => rfl
  | cons _ _ ih => simp [placed,field,List.foldl_cons,ih,weight,Nat.add_assoc]

theorem fields_sum (e start fs) :
    (fieldsAt e start fs).foldl (fun n f => n + f.width) 0 = product e.width fs := by
  rw [←Array.foldl_toList,fields,placed_list,Nat.zero_add,product_spec]

theorem copyable_width (h : Representation.Certified e) (rec_ : e.records[k]? = some fs)
    (pure_ : e.ownerCount (.named k) = 0) : e.width (.named k) = weight e fs.toList := by
  obtain ⟨width,owners,_⟩ := h.product rec_
  rw [←owners,pure_,if_pos rfl,product_spec] at width
  exact width

theorem record_bounds (h : Representation.Certified e) (rec_ : e.records[k]? = some fs)
    (pure_ : e.ownerCount (.named k) = 0) (hit : f ∈ recordFields e (.named k)) :
    f.offset + f.width ≤ e.width (.named k) := by
  rw [copyable_width h rec_ pure_]
  change f ∈ fieldsAt e 0 (e.records.getD k #[]) at hit
  rw [Std.HashMap.getD_eq_getD_getElem?,rec_,Option.getD_some,←Array.mem_toList,fields] at hit
  simpa using (bounds hit).2

end ViveProofs.Surface.Layout.Positions
