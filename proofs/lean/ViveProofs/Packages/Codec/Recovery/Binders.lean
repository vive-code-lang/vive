-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Key

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (clientSignature InputKey)

def Exits (d : Proc) := ∀ n ∈ d.yes ++ d.no, n ∈ d.args.map (·.name)

private def labels (args : List Slot) := args.zipIdx.map fun (s,i) => (s.name,toString i)
private def rename (args : List Slot) (n : String) := (Std.HashMap.ofList (labels args)).getD n n

private theorem position (args : List Slot) (inside : name ∈ args.map (·.name)) :
    ∃ (i : Nat) (s : Slot), args[i]? = some s ∧ s.name = name ∧ rename args name = toString i := by
  have present : name ∈ Std.HashMap.ofList (labels args) := by
    rw [Std.HashMap.mem_ofList, List.contains_iff_mem]
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp inside
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    exact List.mem_map.mpr ⟨(s.name,toString i),List.mem_map.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr hit,rfl⟩,rfl⟩
  let m := Std.HashMap.ofList (labels args)
  let value := m[name]
  have found : (Std.HashMap.ofList (labels args))[name]? = some value := getElem?_pos _ _ present
  have entry := Cost.Cache.picked (labels args) found
  obtain ⟨⟨s,i⟩,pair,eq⟩ := List.mem_map.mp entry
  obtain ⟨key,v⟩ := Prod.mk.inj eq
  refine ⟨i,s,List.mem_zipIdx_iff_getElem?.mp pair,key,?_⟩
  unfold rename
  rw [Std.HashMap.getD_eq_getD_getElem?,found,←v]
  rfl

private theorem injective (xs : List Slot) (left : n ∈ xs.map (·.name)) (right : m ∈ xs.map (·.name))
    (eq : rename xs n = rename xs m) : n=m := by
  obtain ⟨i,s,one,a,h⟩ := position xs left
  obtain ⟨j,t,two,b,k⟩ := position xs right
  have number (n) : (toString n).toNat? = some n := (Wire.Numeral.rendered n).parse
  have parse := congrArg String.toNat? (h.symm.trans (eq.trans k))
  rw [number,number] at parse
  cases Option.some.inj parse
  cases Option.some.inj (one.symm.trans two)
  exact a.symm.trans b

private theorem exitMask (args : List Slot) {s : Slot} (hit : s ∈ args) (names : List String)
    (good : ∀ n ∈ names, n ∈ args.map (·.name)) :
    (names.map (rename args)).contains (rename args s.name) = names.contains s.name := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨m,h,e⟩
    rw [←injective args (good m h) (List.mem_map.mpr ⟨s,hit,rfl⟩) e];exact h
  · exact fun m => ⟨_,m,rfl⟩

/-- Replacing each declared formal name by its ordinal preserves both
    exit masks and the shared-reference input classification. -/
theorem client (h : Exits d) : SSA.signature (clientSignature d) = SSA.signature d := by
  have yes (s) (hit : s ∈ d.args) := exitMask d.args hit d.yes (fun n m => h n (List.mem_append_left _ m))
  have no (s) (hit : s ∈ d.args) := exitMask d.args hit d.no (fun n m => h n (List.mem_append_right _ m))
  have optional {α β : Type} (x : Option α) (f : α → β) : (x.map f).isNone = x.isNone := by cases x <;> rfl
  unfold clientSignature
  split <;> try rfl
  split <;> split <;> try rfl
  all_goals
    apply Array.toList_inj.mp
    simp only [SSA.signature,Proc.exitNames_contains,Id.run,pure,Id.instMonad,Array.toList_map,List.toList_toArray,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro s mem
    simp only [Proc.liveOnExit,Slot.sharedReferenceInput,↓reduceIte,Bool.false_eq_true,optional]
    unfold rename labels at yes no
    rw [yes s mem,no s mem]

theorem withoutLocations (d : Proc) : SSA.signature (InputKey.withoutLocations d) = SSA.signature d := by
  apply Array.toList_inj.mp
  simp only [InputKey.withoutLocations,SSA.signature,Array.toList_map,List.toList_toArray,List.map_map]
  rfl

theorem formal (good : Exits d) : SSA.signature (procedure (InputKey.withoutLocations (clientSignature d))) = SSA.signature d :=
  (withoutLocations _).trans (client good)

end ViveProofs.Packages.Codec.Recovery
