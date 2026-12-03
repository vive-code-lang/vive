-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.HostView.Inventory

namespace Vive.HostView.Schema
open Core

theorem lookup (rs : List Record) (n : String) :
    (catalog rs)[n]? = rs.reverse.find? (·.name == n) := by
  let key := fun (r : Record) => r.name == n
  let rows := fun (r : Record) => (r.name,r)
  have many (ts : List Record) (prior : Catalog) : (prior.insertMany (ts.map rows))[n]? =
      (ts.reverse.find? key).or prior[n]? := by
    induction ts generalizing prior with
    | nil => simp [Std.HashMap.insertMany_nil]
    | cons r ts ih =>
      rw [List.map_cons,Std.HashMap.insertMany_cons,ih,Std.HashMap.getElem?_insert,List.reverse_cons,List.find?_append]
      cases ts.reverse.find? key <;> by_cases h : r.name = n <;> simp [key,h]
  cases rs with
  | nil => simp [catalog]
  | cons r rs =>
    rw [catalog,List.map_cons,Std.HashMap.ofList_cons,many,Std.HashMap.getElem?_insert,List.reverse_cons,List.find?_append]
    by_cases h : r.name = n <;> simp [key,h]

theorem find_select (included : keep n) :
    (select rs keep).find? (·.name == n) = rs.find? (·.name == n) := by
  classical
  unfold select
  rw [List.find?_filter]
  congr 1
  funext r
  by_cases h : r.name = n <;> simp [h,included]

theorem find_omitted (excluded : ¬keep n) : (select rs keep).find? (·.name == n) = none := by
  classical
  apply List.find?_eq_none.mpr
  intro r m same
  exact excluded ((beq_iff_eq.mp same) ▸ (mem_select.mp m).2)

theorem lookup_select (included : keep n) : (catalog (select rs keep))[n]? = (catalog rs)[n]? := by
  classical
  rw [lookup,lookup]
  have rev : (select rs keep).reverse = select rs.reverse keep := by simp [select]
  rw [rev,find_select included]

theorem Uses.mono (use_ : Uses rs start n) (imp : ∀ t, start t → others t) : Uses rs others n := by
  induction use_ with
  | root h name => exact .root (imp _ h) name
  | nested _ row f name ih => exact .nested ih row f name

theorem uses_select (preserved : ∀ n, Uses rs start n → keep n) :
    Uses (select rs keep) start n ↔ Uses rs start n := by
  constructor
  · intro path
    induction path with
    | root h name => exact .root h name
    | nested _ row f name ih =>
      rw [lookup_select (preserved _ ih)] at row
      exact .nested ih row f name
  · intro path
    induction path with
    | root h name => exact .root h name
    | nested prior row f name ih =>
      exact .nested ih ((lookup_select (preserved _ prior)).trans row) f name

theorem select_select (imp : ∀ n, final n → first n) (same : ∀ n, second n ↔ final n) :
    select (select rs first) second = select rs final := by
  classical
  unfold select
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  by_cases h : final r.name
  · simp [same,h,imp _ h]
  · simp [same,h]

theorem schema_select (includes : ∀ n, Uses rs (· ∈ ts) n → keep n) :
    schema (select rs keep) ts = schema rs ts := by
  rw [emitted (fun _ => Iff.rfl),emitted (fun _ => Iff.rfl)]
  exact select_select includes (fun _ => uses_select includes)

end Vive.HostView.Schema
