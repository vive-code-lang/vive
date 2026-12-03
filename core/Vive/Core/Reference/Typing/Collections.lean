-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Simple
import Vive.Core.Reference.Typing.Projection

/-! Typed storage operations preserve the representation of every
    resident element, including the occupancy count of a sparse table. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Fact storage storage_sound sparse sparse_sound growth growth_sound octets octets_sound)

variable {resources : Resources}

def collectionOp : Op → Bool
  | .init .. | .sinit .. | .sput .. | .stake .. | .put .. | .take .. | .smove .. | .exchangeField ..
  | .smoveWithin .. | .srotate .. | .reserve .. | .returnOctets .. => true
  | _ => false

theorem lender_live (h : Reads g f (.returnOctets v root edit)) : Holds f root true := by
  cases edit
  · exact (h.2.1 (.read, root) List.mem_cons_self).1
  · exact (h.2.1 (.write, root) List.mem_cons_self).1

theorem mutable_lender (h : Shape g (.returnOctets v root true)) : g.ty root = .buf .octet := by
  have mutView := h.2.mp rfl
  have src := h.1
  rw [mutView] at src
  unfold Ty.lendsOctets at src
  split at src <;> first | contradiction | assumption

private theorem different {g : Env} (kind : g.ty a = .buf (g.ty e) ∨ g.ty a = .slots (g.ty e)) : e ≠ a := by
  rintro rfl
  rcases kind with h | h <;> have size := congrArg sizeOf h <;> simp at size

theorem Realizes.collections (st : Realizes g f s) (shape : Shape g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (pass : out.ok) (kind : collectionOp op) :
    Realizes g (result g f op true) out.slots := by
  let a := row g f
  let ty := fun i => layout g.records (g.ty i)
  have memory : Published g.records out.slots (storage g.records a ty op) :=
    fun _ e => positive (storage_sound st.facts ran e) pass
  have table : Published g.records out.slots (sparse g.records a op) :=
    fun _ e => positive (sparse_sound st.facts ran e) pass
  have reserve_ : Published g.records out.slots (growth a op) :=
    fun _ e => positive (growth_sound st.facts ran e) pass
  have loan : Published g.records out.slots (octets a op) :=
    fun _ e => positive (octets_sound st.facts ran e) pass
  have base := st.describes
  have refs := sources reads
  cases op <;> try contradiction
  case returnOctets v src edit =>
    cases edit
    · exact base.realizes (loan _ rfl)
    · have cell := live_fact (g := g) (lender_live reads)
      rw [mutable_lender shape, layout] at cell
      simp only [octets, a, cell, beq_self_eq_true, Bool.or_true, ↓reduceIte, published_some] at loan
      exact base.realizes loan
  all_goals
    simp only [Shape] at shape
    operand_facts at refs
    reduce_writes
  case init | sinit =>
    split at shape <;> try contradiction
    rename_i t eq
    simp [storage, ty, eq, layout, published_some] at memory
    apply Describes.realizes _ memory
    exact base.write (by rw [eq]; rfl)
  case sput t _ i | put t i =>
    have apart : i ≠ t := different (g := g) (by first | exact .inl shape | exact .inr shape)
    simp [storage, a, refs, shape, layout, data_fits, published_some] at memory
    apply Describes.realizes _ memory
    exact (base.clear i).same (by
      simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_ne apart]
      rw [← Array.getD_eq_getD_getElem?, ← Array.getElem!_eq_getD, refs.2, shape]
      rfl)
  case stake | take =>
    simp only [storage, a, refs, shape, layout, pure, published_some] at memory
    exact (base.write (stored_kind _)).realizes memory
  case smoveWithin | srotate =>
    split at shape <;> try contradiction
    rename_i t eq
    simp [sparse, a, refs, eq, layout, published_some] at table
    exact base.realizes table
  case smove =>
    obtain ⟨kind, same⟩ := shape
    split at kind <;> try contradiction
    rename_i t eq
    simp [sparse, a, refs, ← same, eq, layout, published_some] at table
    exact base.realizes table
  case reserve =>
    split at shape <;> try contradiction
    all_goals
      rename_i eq
      simp [growth, a, refs, eq, layout, published_some] at reserve_
      exact base.realizes reserve_
  case exchangeField a_ _ field item =>
    obtain ⟨_, kind, selected⟩ := shape
    split at kind <;> try contradiction
    rename_i n args eq
    rw [eq] at selected
    change ((g.fields (.named n args)).bind (·[field]?)) = some (g.ty item) at selected
    obtain ⟨ts, record_, pos⟩ := Option.bind_eq_some.mp selected
    have fieldShape := product_layout record_
    have indexed : ty a_ = .indexed (.named n args) := by simp [ty, eq, layout]
    simp [sparse, a, refs.1, refs.2, show layout g.records (g.ty a_) = _ from indexed, fieldShape, pos,
      data_fits, ↓reduceIte, Option.bind_some, published_some] at table
    apply Describes.realizes _ table
    exact base.update (reads.2.1 (.update,item) List.mem_cons_self).1.1 (stored_kind _)

end Vive.Core.Reference.Typed
