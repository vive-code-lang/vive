-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Schema
import ViveProofs.Parser.Cursor
import Vive.Identifier.Distinct
import Std.Data.HashMap.Lemmas

/-! Source invariants checked before projection into a Core signature.
    Success places that reuse inputs are either absent result sites
    or taken inputs of matching type. Both completion lists and the
    complete formal allocation have unique names. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface.Frame.Logical (Parameter Schema)

def FitsSuccess (p : Schema) (x : Parameter) :=
  ∀ y, p.known[x.name]? = some y → (y.mode = "out" ∨ y.mode = "take") ∧ x.ty = y.ty

def FitsFailure (p : Schema) (x : Parameter) :=
  (∀ y, p.known[x.name]? = some y → y.ty = x.ty) ∧
  (∀ y ∈ p.outputs, y.name = x.name → y.ty = x.ty)

structure Legal (p : Schema) : Prop where
  unshadowed : ∀ x ∈ p.added, x.name ∉ p.inputs.filterMap (·.inputPath.head?)
  trailingResults : ∀ x ∈ p.outputs.dropWhile (·.defaultValue?.isNone), x.defaultValue?.isSome
  success : ∀ x ∈ p.outputs, FitsSuccess p x
  error : ∀ x ∈ p.errors, FitsFailure p x
  allocated : ((p.declared ++ p.added).map Parameter.name).Nodup
  outputs : (p.outputs.map Parameter.name).Nodup
  failure : p.failure.Nodup
  returned : ∀ f ∈ p.failure, f ∈ p.allowed

theorem success_iff : p.successFits x ↔ FitsSuccess p x := by
  unfold Schema.successFits FitsSuccess
  cases p.known[x.name]? <;> simp

open Vive.Surface.Frame.Logical (PlaceTable indexPlaces)
open Std (HashMap)

private theorem indexed (ps : List Parameter) : indexPlaces ps = HashMap.ofList (ps.map fun p => (p.name,p)) := by
  have many (xs : List Parameter) (m : PlaceTable) :
      xs.foldl (fun table x => table.insert x.name x) m = m.insertMany (xs.map fun x => (x.name,x)) := by
    induction xs generalizing m with
    | nil => simp
    | cons _ _ ih => simp [HashMap.insertMany_cons,ih]
  unfold indexPlaces
  cases ps <;> simp [HashMap.ofList_cons,HashMap.insertMany_cons,many]

theorem contains_place (ps : List Parameter) : (indexPlaces ps).contains n ↔ n ∈ ps.map Parameter.name := by
  rw [indexed,HashMap.contains_ofList]
  simp [Function.comp_def]

theorem lookup_place (unique : (ps.map Parameter.name).Nodup) :
    (indexPlaces ps)[n]? = some x ↔ x ∈ ps ∧ x.name = n := by
  have distinct : (ps.map fun p => (p.name,p)).Pairwise (fun a b => (a.fst == b.fst) = false) := by
    simpa [List.Nodup,List.pairwise_map] using unique
  have atName (y : Parameter) (h : y ∈ ps) : (indexPlaces ps)[y.name]? = some y := by
    rw [indexed]
    exact HashMap.getElem?_ofList_of_mem (by simp) distinct (List.mem_map.mpr ⟨y,h,rfl⟩)
  constructor
  · intro eq
    have used : (indexPlaces ps).contains n := by rw [HashMap.contains_eq_isSome_getElem?,eq]; rfl
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp ((contains_place ps).mp used)
    rw [atName y mem] at eq
    cases Option.some.inj eq
    exact ⟨mem,rfl⟩
  · rintro ⟨mem,rfl⟩
    exact atName _ mem

theorem error_iff (unique : (p.outputs.map Parameter.name).Nodup) (mem : x ∈ p.errors) : p.failureFits x ↔ FitsFailure p x := by
  have ok (f : Option Parameter) : !f.any (·.ty != x.ty) ↔ ∀ y, f = some y → y.ty = x.ty := by
    cases f <;> simp
  simp only [Schema.failureFits,FitsFailure,p.indexed (List.ne_nil_of_mem mem),Bool.and_eq_true,ok,lookup_place unique,and_imp]

private theorem each_iff {xs : List α} : Reads (Schema.each site xs ok message) s u t ↔
    (∀ x ∈ xs, ok x = true) ∧ s = t := by
  cases u
  have all : (∀ x ∈ xs, ok x = true) ↔ xs.find? (!ok ·) = none := by simp
  rw [all]
  unfold Schema.each
  cases xs.find? (!ok ·) <;> simp

private theorem distinct_iff : Reads (Schema.distinctNames site kind names) s u t ↔ names.Nodup ∧ s = t := by
  cases u
  unfold Schema.distinctNames
  rw [← Vive.Identifier.distinct_iff (kind := kind) (name := toString) (u := ())]
  cases Vive.Identifier.distinct kind names <;> simp

theorem validate_iff : Reads (Schema.validate p site) s u t ↔ Legal p ∧ s = t := by
  cases u
  simp [Schema.validate,Schema.trailingDefaults,Std.HashSet.contains_ofList,each_iff,reads_ite,success_iff,distinct_iff,and_assoc,exists_and_left]
  have returned : (p.failure = [] ∧ s = t ∨
      p.failure ≠ [] ∧ (∀ f ∈ p.failure, f ∈ p.allowed) ∧ s = t) ↔
      (∀ f ∈ p.failure, f ∈ p.allowed) ∧ s = t := by
    by_cases empty : p.failure = [] <;> simp [empty]
  rw [returned]
  constructor
  · rintro ⟨fresh,results,success,error,allocation,outputs,failure,ret,rfl⟩
    exact ⟨⟨by simpa using fresh,results,success,fun x mem => (error_iff outputs mem).mp (error x mem),
      by simpa using allocation,outputs,failure,ret⟩,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨by simpa using h.unshadowed,h.trailingResults,h.success,fun x mem => (error_iff h.outputs mem).mpr (h.error x mem),
      by simpa using h.allocated,h.outputs,h.failure,h.returned,rfl⟩

theorem Legal.inputs (h : Legal s) : (s.declared.map Parameter.name).Nodup := by
  have n := h.allocated
  rw [List.map_append] at n
  exact (List.pairwise_append.mp n).1

end ViveProofs.Parser.Headers
