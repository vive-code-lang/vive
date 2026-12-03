-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Receipts.Formals
import Vive.Compiler.Package.Recipes

/-! Resident edits are read by their owning declaration and emitted
    only for members discovered in the translation unit's own closure. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package

def keys (l : Placement) (u : UnitReads) := u.bodies ++ u.boundaries ++ u.bodies.map (fun n => (source l n).decl.name)

def kept (l : Placement) (names : List String) := l.workers.graph.residentEdits.filter (names.contains ·.1)

variable {l r : Placement} {u : UnitReads} {n : String} {names : List String} {f : String → Bool}

theorem keys_read (k : n ∈ u.bodies ∨ n ∈ u.boundaries) : n ∈ keys l u := by
  exact List.mem_append_left _ (List.mem_append.mpr k)

theorem keys_body (k : n ∈ u.bodies) : (source l n).decl.name ∈ keys l u :=
  List.mem_append_right _ (List.mem_map.mpr ⟨n,k,rfl⟩)

private theorem selectRows (l : Placement) (within : ∀ n, f n = true → n ∈ names) :
    (kept l names).filter (f ·.1) = l.workers.graph.residentEdits.filter (f ·.1) := by
  unfold kept
  rw [List.filter_filter]
  congr 1
  funext row
  cases hit : f row.1
  · simp [hit]
  · simp [hit,within _ hit]

theorem residents (eq : kept l names = kept r names) (within : ∀ n, f n = true → n ∈ names) :
    l.workers.graph.residentEdits.filter (f ·.1) = r.workers.graph.residentEdits.filter (f ·.1) := by
  rw [←selectRows l within,←selectRows r within,eq]

private theorem table {xs : List (String × α)} (used : n ∈ names) :
    (Std.HashMap.ofList (xs.filter (names.contains ·.1)))[n]? = (Std.HashMap.ofList xs)[n]? := by
  have aux (xs : List (String × α)) (t s : Std.HashMap String α) (same : t[n]? = s[n]?) :
      (t.insertMany (xs.filter (names.contains ·.1)))[n]? = (s.insertMany xs)[n]? := by
    induction xs generalizing t s with
    | nil => simpa using same
    | cons row xs ih =>
      obtain ⟨k,v⟩ := row
      by_cases hit : k ∈ names
      · simp only [List.filter_cons,List.contains_iff_mem,hit,↓reduceIte,Std.HashMap.insertMany_cons]
        apply ih
        simp [Std.HashMap.getElem?_insert,same]
      · have ne : k ≠ n := fun eq => hit (eq.symm ▸ used)
        simp only [List.filter_cons,List.contains_iff_mem,hit,↓reduceIte,Std.HashMap.insertMany_cons]
        apply ih
        simp [Std.HashMap.getElem?_insert,ne,same]
  exact aux xs {} {} rfl

theorem target (eq : kept l names = kept r names) (hit : n ∈ names) :
    (Std.HashMap.ofList l.workers.graph.residentEdits)[n]? = (Std.HashMap.ofList r.workers.graph.residentEdits)[n]? := by
  have lookup := congrArg (fun (rows : List (String × ResidentCall)) => (Std.HashMap.ofList rows)[n]?) eq
  simpa only [kept,table hit] using lookup

end ViveProofs.Packages.Receipts
