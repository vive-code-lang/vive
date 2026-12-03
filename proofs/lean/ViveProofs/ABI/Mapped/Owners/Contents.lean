-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Owners.Checker
import Vive.C.Mapped.Owners.Execution
import ViveProofs.ABI.Mapped.Bodies.Frames
import Vive.Core.Reference.Machine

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
  | word => exact .word
  | flag => exact .flag
  | product eq => exact .product eq
  | owner h => exact .owner h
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

theorem fresh (mode : Flavor) (id n : Nat) :
    (Contents.new mode n).Supplied (Vive.C.Mapped.Owners.fresh mode id n).data (Array.replicate n 0) := by
  constructor
  · simp [Contents.new,Vive.C.Mapped.Owners.fresh]
  · simp [Contents.new]
  · intro i known
    have zero : mode = .zeroed := by simpa [Contents.knows,Contents.new] using known
    by_cases lt : i < n <;> simp [Vive.C.Mapped.Owners.fresh,zero,lt]

theorem updated (old : plan.Supplied data words) (lt : i < plan.count) (word : UInt64) :
    (plan.store i).Supplied (data.set! i (some word)) (words.set! i word) := by
  have left : i < data.size := old.physical ▸ lt
  have right : i < words.size := old.logical ▸ lt
  constructor
  · simpa [Contents.store] using old.physical
  · simpa [Contents.store] using old.logical
  intro j hit
  by_cases eq : i = j
  · subst j
    simp [left,right,Array.set!_eq_setIfInBounds]
  have known : plan.knows j := by simpa [Contents.knows,Contents.store,eq,Ne.symm eq] using hit
  simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne eq] using old.reads j known

theorem read (h : plan.Supplied data words) (lt : i < plan.count) (known : plan.knows i) :
    ∃ v, data[i]? = some (some v) ∧ words[i]? = some v := by
  have bound : i < words.size := h.logical ▸ lt
  refine ⟨words[i],?_,getElem?_pos words i bound⟩
  rw [h.reads i known,getElem?_pos words i bound]
  rfl

end ViveProofs.ABI.Mapped.Owners
