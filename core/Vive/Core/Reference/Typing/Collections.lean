-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Outputs
import Vive.Core.Reference.Typing.Simple
import Vive.Core.Reference.Typing.Projection

/-! Typed storage operations preserve the representation of every
    resident element, including the occupancy count of a sparse table. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Fact Edges chose storage storage_sound sparse sparse_sound growth growth_sound)

variable {resources : Resources}

def collectionOp : Op → Bool
  | .init .. | .sinit .. | .sput .. | .stake .. | .put .. | .take .. | .smove .. | .exchangeField ..
  | .smoveWithin .. | .srotate .. | .reserve .. => true
  | _ => false

theorem container_distinct {g : Env} (kind : g.ty a = .buf (g.ty e) ∨ g.ty a = .slots (g.ty e)) : e ≠ a := by
  rintro rfl
  rcases kind with h | h <;> have size := congrArg sizeOf h <;> simp at size

def collection (g : Env) (f : Frame) (op : Op) :=
  let a := row g f
  storage g.records a (fun i => layout g.records (g.ty i)) op <|> sparse g.records a op <|> growth a op

theorem Realizes.derive_collection (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (kind : collectionOp op) : Derived g (result g f op true) (collection g f op) := by
  let a := row g f
  let ty := fun i => layout g.records (g.ty i)
  have base := st.describes
  have refs := sources reads
  cases op <;> try contradiction
  all_goals
    simp only [Shape] at shape
    operand_facts at refs
    simp only [collection,storage,sparse,growth]
    reduce_writes
  case init | sinit =>
    split at shape <;> try contradiction
    rename_i t eq
    simp [eq,layout]
    exact base.write (by rw [eq]; rfl)
  case sput t _ i | put t i =>
    have apart : i ≠ t := container_distinct (g := g) (by first | exact .inl shape | exact .inr shape)
    simp [refs,shape,layout,data_fits]
    exact (base.clear i).same (by
      simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_ne apart]
      rw [← Array.getD_eq_getD_getElem?, ← Array.getElem!_eq_getD, refs.2, shape]
      rfl)
  case stake t _ i | take t i =>
    simp only [refs,shape,layout,pure,Option.some_or,derived_some]
    exact base.write (stored_kind _)
  case smoveWithin | srotate =>
    split at shape <;> try contradiction
    rename_i t eq
    simp [refs,eq,layout]
    exact base
  case smove =>
    obtain ⟨kind, same⟩ := shape
    split at kind <;> try contradiction
    rename_i t eq
    simp [refs,← same,eq,layout]
    exact base
  case reserve =>
    split at shape <;> try contradiction
    all_goals
      rename_i eq
      simp [refs,eq,layout]
      exact base
  case exchangeField a_ _ field item =>
    obtain ⟨_, kind, selected⟩ := shape
    split at kind <;> try contradiction
    rename_i n args eq
    rw [eq] at selected
    change ((g.fields (.named n args)).bind (·[field]?)) = some (g.ty item) at selected
    obtain ⟨ts, record_, pos⟩ := Option.bind_eq_some.mp selected
    have fieldShape := product_layout record_
    have indexed : ty a_ = .indexed (.named n args) := by simp [ty, eq, layout]
    simp [refs.1,refs.2,show layout g.records (g.ty a_) = _ from indexed,fieldShape,pos,data_fits]
    exact base.update (reads.2.1 (.update,item) List.mem_cons_self).1.1 (stored_kind _)

theorem Realizes.collection_step (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (kind : collectionOp op) : Transfer g f s m op out := by
  obtain ⟨_,known,described⟩ := st.derive_collection shape reads kind
  refine ⟨_,described,?_⟩
  have guard (free : ∀ i, (.write,i) ∈ (operands op).1 → Ownership.Room s i) :
      Ownership.Ports g.records (row g f) s op := by
    cases op <;> first | contradiction | rfl | skip
    case init | sinit => exact free _ (by operand_facts at ⊢)
    case put | sput =>
      exact bne_iff_ne.mpr (container_distinct (g := g) (by first | exact .inl shape | exact .inr shape)).symm
    case take | stake =>
      apply Bool.and_eq_true_iff.mpr
      refine ⟨bne_iff_ne.mpr (container_distinct (g := g) (by first | exact .inl shape | exact .inr shape)).symm,?_⟩
      rw [vacant_fact reads.2.2.2]
      rfl
    case exchangeField => exact bne_iff_ne.mpr shape.1
  rcases chose known with h | h
  · exact (storage_sound st.facts ran h).under (fun ok => guard ok.1)
  rcases chose h with h | h
  · exact (sparse_sound st.facts ran h).under (fun ok => guard ok.1)
  · exact (growth_sound st.facts ran h).under (fun ok => guard ok.1)

end Vive.Core.Reference.Typed
