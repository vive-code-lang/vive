-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Simple
import Vive.Core.Reference.Typing.Projection

/-! A borrow publishes a reference to the declared nominal field or
    resident type. A slice retains that type throughout its range. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Fact residentOf elements slices slices_sound projection projection_sound)

variable {resources : Resources}

private theorem cell_type (valid : Shape g (.borrowCell dst src i)) :
    ∃ t, g.ty dst = .ref t ∧ residentOf g.records (.data (layout g.records (g.ty src))) t := by
  simp only [Shape] at valid
  generalize g.ty src = container at valid ⊢
  obtain ⟨ok, item⟩ := valid
  cases container <;> try contradiction
  case' ref root => cases root <;> try contradiction
  all_goals
    rename_i t
    refine ⟨t, (Option.some.inj item).symm, ?_⟩
    simp [residentOf, elements, layout, Fact.kind]

private theorem slice_type (valid : Shape g (.openSlice dst src i n)) :
    ∃ t, g.ty dst = .slice t ∧ residentOf g.records (.data (layout g.records (g.ty src))) t := by
  simp only [Shape] at valid
  generalize g.ty src = container at valid ⊢
  obtain ⟨ok, item⟩ := valid
  cases container <;> try contradiction
  case' ref root => cases root <;> try contradiction
  all_goals
    rename_i t
    refine ⟨t, (Option.some.inj item).symm, ?_⟩
    simp [residentOf, elements, layout, Fact.kind]

def viewOp (op : Op) := op matches .borrow .. | .borrowCell .. | .openSlice .. | .openSpan ..

theorem Realizes.views (st : Realizes g f s) (types : HasOperands g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (pass : out.ok) (kind : viewOp op) :
    Realizes g (result g f op true) out.slots := by
  let ty := fun i => layout g.records (g.ty i)
  have range_ : Published g.records out.slots (slices g.records (row g f) ty op) :=
    fun _ e => positive (slices_sound st.facts ran e).next pass
  have reference : Published g.records out.slots (projection g.records (row g f) ty op) :=
    fun _ e => positive (projection_sound st.facts ran e) pass
  have shape := types.1
  have bounds := types.2.1
  have refs := sources reads
  cases op <;> try contradiction
  case borrow d i path =>
    obtain ⟨t, selected, want⟩ := Option.map_eq_some.mp shape
    have read := project_layout selected
    have src : (row g f)[i]! = .data (ty i) := by
      operand_facts at refs
      cases dir : path.indirect <;> simpa [dir, ty] using refs
    have target : ty d = .reference t := by simp [ty, ← want, layout]
    change FrameOccupancy.Composition.selected _ (.data (ty i)) path = _ at read
    simp [projection, target, src, read, published_some] at reference
    reduce_writes
    cases dir : path.indirect <;> simp [dir] <;> apply Describes.realizes _ reference
    all_goals exact st.describes.write (by rw [← want]; rfl)
  all_goals
    operand_facts at refs bounds
    reduce_writes
  case borrowCell d i x =>
    obtain ⟨t, want, allowed⟩ := cell_type shape
    have target : ty d = .reference t := by simp [ty, want, layout]
    simp [projection, target, refs, allowed, published_some] at reference
    apply Describes.realizes _ reference
    exact st.describes.write (by rw [want]; rfl)
  case openSlice d i x n =>
    obtain ⟨t, want, allowed⟩ := slice_type shape
    have target : ty d = .slice t := by simp [ty, want, layout]
    have plain : Ownership.disposable g.records (row g f)[d]! :=
      row_disposable (by rw [st.width]; exact bounds.2) (by rw [want]; rfl)
    simp [slices, target, plain, refs, allowed, published_some] at range_
    apply Describes.realizes _ range_
    exact st.describes.write (by rw [want]; rfl)
  case openSpan d i x n =>
    have plain : Ownership.disposable g.records (row g f)[d]! :=
      row_disposable (by rw [st.width]; exact bounds.2) (by rw [shape.2.1]; rfl)
    simp [slices, plain, published_some] at range_
    apply Describes.realizes _ range_
    exact st.describes.write (by rw [shape.2.1]; rfl)

end Vive.Core.Reference.Typed
