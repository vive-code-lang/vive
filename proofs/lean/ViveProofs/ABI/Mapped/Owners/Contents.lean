-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Owners.Checker
import Vive.C.Mapped.Owners.Execution
import ViveProofs.ABI.Mapped.Bodies.Frames
import Vive.Core.Reference.Machine
import ViveProofs.Renderer.Owners.Runtime

/-! Physical initialized words represent the corresponding logical
owner elements. Changes to the allocator ledger preserve every
borrowed member and byte region. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

variable {schema : Native.MappedC.Schema} {space : Space} {mem other : Memory} {slots : Slots} {c : Cells}
variable {plan : Contents} {data : Data} {words : Array UInt64}

theorem moved (rep : Rep schema space mem ty cell value) (preserve : other.regions = mem.regions) :
    Rep schema space other ty cell value := by
  induction rep with
  | lowWord x => exact .lowWord x
  | fixed fit => exact .fixed fit
  | octet b => exact .octet b
  | word => exact .word
  | flag => exact .flag
  | excluded ne => exact .excluded ne
  | tagged arm left right _ ih => exact .tagged arm left right ih
  | product eq left right _ ih => exact .product eq left right ih
  | owner h => exact .owner h
  | vector fit => exact .vector fit
  | fullOwner fit => exact .fullOwner fit
  | text valid size seek data =>
    exact .text valid size (by unfold Bodies.bytes; rw [preserve]; exact seek) data
  | object alive members _ ih => exact .object alive members ih
  | sequence elem fits size bound _ ih => exact .sequence elem fits size bound ih

theorem transport (current : Holds schema space mem row c slots) (regions : other.regions = mem.regions) :
    Holds schema space other row c slots := fun {_ _} h => moved (current h) regions

theorem retained (current : Holds schema space mem row c slots) (live : (d,.owner plan) ∈ row) :
    ∃ id data words, c d = some (.owner ⟨some id,data⟩) ∧ liveAt slots d = .ok (.owner id words) ∧
      Contents.Supplied plan data words := by
  obtain ⟨_,_,phys,seen,rep⟩ := current.get live
  cases rep with | owner h => exact ⟨_,_,_,phys,seen,h⟩

open Vive.C.Mapped.Owners (Setup)
open Vive.C.Owners.Allocation (Store clearWords)
open Vive.Compiler.Optimization.OwnerDefaults (Covered Includes)

private theorem known_before (p : Contents) (xs : List Store)
    (known : (p.initialized xs).knows i) (miss : ¬Covered (xs.map Store.range) i) : p.knows i := by
  induction xs generalizing p with
  | nil => exact known
  | cons x xs ih =>
    have absent : ¬Includes x.range i ∧ ¬Covered (xs.map Store.range) i := by simpa [Covered] using miss
    exact Contents.prior_known (ih _ known absent.2) absent.1

private theorem clear_size (xs : List Store) (data : Data) : (xs.foldl clearWords data).size = data.size := by
  induction xs generalizing data with
  | nil => rfl
  | cons x xs ih => simp [ih,clearWords]

theorem fresh (mode : Setup) (id n : Nat) :
    (Contents.new mode n).Supplied (mode.apply (Vive.C.Mapped.Owners.fresh mode.flavor id n)).data
      (Array.replicate n 0) := by
  constructor
  · simp [Contents.new,Contents.initialized_count,Contents.bare,Setup.apply,Vive.C.Mapped.Owners.fresh,clear_size]
  · simp [Contents.new,Contents.initialized_count,Contents.bare]
  · intro i known
    simp only [Setup.apply,Renderer.Owners.fill]
    by_cases lt : i < n
    · by_cases hit : Covered (mode.stores.map Store.range) i
      · simp [Vive.C.Mapped.Owners.fresh,lt,hit]
      · have zero : mode.flavor = .zeroed := Contents.bare_known (known_before _ _ known hit) lt
        simp [Vive.C.Mapped.Owners.fresh,lt,hit,zero]
    · simp [Vive.C.Mapped.Owners.fresh,lt]

theorem copied (data : Array UInt64) : (Contents.bare .zeroed data.size).Supplied (data.map some) data :=
  ⟨by simp [Contents.bare],rfl,by simp⟩

theorem updated (old : plan.Supplied data words) (lt : i < plan.count) (word : UInt64) :
    (plan.store i).Supplied (data.set! i (some word)) (words.set! i word) := by
  have left : i < data.size := old.physical ▸ lt
  have right : i < words.size := old.logical ▸ lt
  constructor
  · simpa [Contents.store,Contents.cover] using old.physical
  · simpa [Contents.store,Contents.cover] using old.logical
  intro j hit
  by_cases eq : i = j
  · subst j
    simp [left,right,Array.set!_eq_setIfInBounds]
  have known : plan.knows j := Contents.prior_known (cut := (i,i+1)) hit (by unfold Contents.contains; omega)
  simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne eq] using old.reads j known

theorem read (h : plan.Supplied data words) (lt : i < plan.count) (known : plan.knows i) :
    ∃ v, data[i]? = some (some v) ∧ words[i]? = some v := by
  have bound : i < words.size := h.logical ▸ lt
  refine ⟨words[i],?_,getElem?_pos words i bound⟩
  rw [h.reads i known,getElem?_pos words i bound]
  rfl

end ViveProofs.ABI.Mapped.Owners
