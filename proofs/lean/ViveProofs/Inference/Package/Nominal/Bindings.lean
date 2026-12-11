-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Nominal.Graph
import Vive.Surface.Package.Archive.Header

/-! The producer pins exactly the qualified names that occur in
    the transitive closure of its published signatures and types. -/
namespace ViveProofs.Inference.Package.Nominal
open Vive.Surface Vive.Surface.Package

open Std (HashMap HashSet)

def roots (m : Interface) := m.payload.publicTypes ++
  (m.payload.functions ++ m.payload.finalizers).toList.flatMap Member.typeNames

def Needs (m : Interface) := Reachable m.types (roots m)

theorem needs (m : Interface) : n ∈ m.payload.names ↔ Needs m n := by
  change n ∈ (TypeGraph.visit m.types {} (roots m)).toList ↔ _
  rw [HashSet.mem_toList, visit_iff]; rfl

theorem public_type {m : Interface} {n : String} :
    n ∈ m.payload.publicTypes ↔ ∃ d, m.types[n]? = some d ∧ d.isPublic := by
  change n ∈ m.types.toList.filterMap _ ↔ _
  simp [HashMap.mem_toList_iff_getElem?_eq_some, ←and_assoc, exists_and_right]

theorem needs_public {m : Interface} {n : String} (decl : m.types[n]? = some d) (pub : d.isPublic) : Needs m n :=
  .root (List.mem_append_left _ (public_type.mpr ⟨d,decl,pub⟩))

theorem needs_member {m : Interface} (mem : f ∈ m.payload.functions ++ m.payload.finalizers)
    (name : n ∈ f.typeNames) : Needs m n :=
  .root (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,Array.mem_toList.mpr mem,name⟩))

private theorem many {α : Type} (xs : List (String × α)) (m : HashMap String α) (k : String) :
    (m.insertMany xs)[k]? = (xs.reverse.lookup k).or m[k]? := by
  induction xs generalizing m with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨n,v⟩ := p
    rw [HashMap.insertMany_cons, ih, List.reverse_cons, List.lookup_append, List.lookup_cons, HashMap.getElem?_insert]
    cases xs.reverse.lookup k <;> cases h : k == n <;> simp_all [eq_comm (a := n)]

theorem ofList_iff {α : Type} (xs : List (String × α)) (k : String) (v : α)
    (functional : ∀ a b, (k,a) ∈ xs → (k,b) ∈ xs → a = b) :
    (HashMap.ofList xs)[k]? = some v ↔ (k,v) ∈ xs := by
  have lookup : (HashMap.ofList xs)[k]? = xs.reverse.lookup k := by
    change (({} : HashMap String α).insertMany xs)[k]? = _
    simp [many]
  rw [lookup]
  have mem (a : α) (hit : xs.reverse.lookup k = some a) : (k,a) ∈ xs := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    rw [←List.mem_reverse,eq]
    simp
  refine ⟨mem _,fun h => ?_⟩
  have any_ : (xs.reverse.lookup k).isSome := by simp [List.lookup_isSome_iff]; exact ⟨_,h⟩
  obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp any_
  rw [hit,functional _ _ (mem w hit) h]

def anchored (s : Scope) (m : Interface) := m.pin s m.payload.names

def Used (m : Interface) (q : String) := ∃ name label, Needs m name ∧ qualified name = some (q,label)

private theorem origin_iff (s : Scope) (m : Interface) :
    s.typeOrigin m name = some (q,v) ↔
      (∃ label, qualified name = some (q,label)) ∧ (s.binding? m q).toOption.map Interface.origin = some v := by
  unfold Scope.typeOrigin
  cases qual : qualified name with
  | none => simp
  | some pair =>
    obtain ⟨key,label⟩ := pair
    by_cases same : key = q
    · subst key
      cases h : (s.binding? m q).toOption <;> simp [h]
    · cases h : (s.binding? m key).toOption <;> simp [h,same]

theorem pinned (s : Scope) (m : Interface) (q v : String) :
    (anchored s m).typeBindings[q]? = some v ↔ Used m q ∧ (s.binding? m q).toOption.map Interface.origin = some v := by
  let xs := m.payload.names.filterMap (s.typeOrigin m)
  have pairs (key) : (q,key) ∈ xs ↔ Used m q ∧ (s.binding? m q).toOption.map Interface.origin = some key := by
    simp only [xs,List.mem_filterMap,origin_iff,needs,Used,←and_assoc,exists_and_right,exists_and_left]
  change (HashMap.ofList xs)[q]? = some v ↔ _
  rw [ofList_iff, pairs]
  intro a b left right
  exact Option.some.inj (((pairs a).mp left).2.symm.trans ((pairs b).mp right).2)

theorem publish (s : Scope) (m : Interface) : m.publish s = (anchored s m).api := rfl

end ViveProofs.Inference.Package.Nominal
