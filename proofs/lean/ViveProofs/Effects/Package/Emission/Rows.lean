-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Emission.Header
import ViveProofs.Effects.Package.Batch

/-! Publication emits one logical header per input module. The
    resulting JSON object is keyed by the originating module. -/
namespace ViveProofs.Effects.Package.Emission
open Vive.Surface
open Vive.Surface.Package
open ViveProofs.Json (field?)

def row (scope : Scope) (env : TypeEnv) (m : Interface) := (m.origin,(view scope env m).api)

private theorem append (scope : Scope) (env : TypeEnv) (ms : List Interface) (acc : Publication) :
    (ms.foldl (Publication.add scope env) acc).entries.toList = acc.entries.toList ++ ms.map (row scope env) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    rw [List.foldl_cons,ih]
    have one : (Publication.add scope env acc m).entries = acc.entries.push (row scope env m) := by
      unfold Publication.add row
      have eq := header_eq env m acc.sealed
      cases h : Publication.header env m acc.sealed
      rw [h] at eq
      unfold view
      rw [←eq]
      rfl
    simp [one]

theorem entries (scope : Scope) (env : TypeEnv) (ms : Array Interface) : (Publication.build scope env ms).entries = ms.map (row scope env) := by
  apply Array.toList_inj.mp
  rw [Publication.build,←Array.foldl_toList,append,Array.toList_map]
  rfl

def pick (ms : Array Interface) (k : String) := ms.toList.reverse.find? (fun m => k == m.origin)

private theorem get (scope : Scope) (env : TypeEnv) (xs : List Interface) (k : String) :
    (xs.map (row scope env)).lookup k = (xs.find? fun m => k == m.origin).map (fun m => (view scope env m).api) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons]
    change ((x.origin,(view scope env x).api) :: xs.map (row scope env)).lookup k = _
    cases h : k == x.origin <;> simp [List.lookup,List.find?,h,ih]

theorem field (scope : Scope) (env : TypeEnv) (ms : Array Interface) (key : String) :
    field? (Publication.build scope env ms).logical key = (pick ms key).map (fun m => (view scope env m).api) := by
  rw [Publication.logical,Json.get,entries,Array.toList_map,←List.map_reverse,get]
  rfl

def Owns (ms : Array Interface) (m : Interface) := ∀ u ∈ ms, u.origin = m.origin → u = m

theorem owned (known : Loaded s ms) (mem : m ∈ ms) : Owns ms m := by
  intro u hit eq
  have h := known _ hit
  unfold Known at h
  rw [eq] at h
  exact Option.some.inj (h.symm.trans (known m mem))

theorem selects (mem : m ∈ modules) (one : Owns modules m) : pick modules m.origin = some m := by
  unfold pick
  cases got : modules.toList.reverse.find? (fun x => m.origin == x.origin)
  · have off := List.find?_eq_none.mp got m (List.mem_reverse.mpr (Array.mem_toList.mpr mem))
    simp at off
  · have present := Array.mem_toList.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some got))
    exact congrArg some (one _ present (beq_iff_eq.mp (List.find?_some (p := fun (x : Interface) => m.origin == x.origin) got)).symm)

theorem sent (mem : m ∈ modules) (one : Owns modules m) :
    field? (Publication.build scope env modules).logical m.origin = some (view scope env m).api := by
  rw [field,selects mem one]; rfl

end ViveProofs.Effects.Package.Emission
