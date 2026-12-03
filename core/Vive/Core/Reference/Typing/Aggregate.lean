-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Fields
import Vive.Core.Reference.Typing.VariantLayout

/-! Packing, injection and case selection transport the complete
    physical type of each constructor field. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Fact Facts CanPack aggregate aggregate_sound variants variants_sound unpack borrowFields)

variable {resources : Resources}

private theorem can_pack {a : Facts} {ids : List Nat} {g : Env}
    (src : ∀ i ∈ ids, a[i]! = .data (layout g.records (g.ty i))) : CanPack g.records a ids (ids.map g.ty) := by
  refine ⟨by simp, ?_⟩
  intro pair hit
  obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp hit
  rw [List.getElem_zip, List.getElem_map, src _ (List.getElem_mem _)]
  exact data_fits

private theorem borrow_as_fields (src : Fact) (a : Facts) (ids : List Nat) (ts : List Ty) :
    borrowFields src a ids ts = unpack rs a ids (ts.map Ty.ref) src.root := by
  induction ids generalizing a ts with
  | nil => rfl
  | cons i ids ih =>
    cases ts with
    | nil => rfl
    | cons t rest => exact ih (a.set! i (src.borrow (.reference t))) rest

def aggregateOp (op : Op) := op matches .pack .. | .unpack .. | .inject .. | .caseOf ..

theorem Realizes.aggregateSlots (forms : RecordForms g.records) (tagsFit : WordTags g.records)
    (st : Realizes g f s) (types : HasOperands g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (pass : out.ok) (kind : aggregateOp op) :
    Realizes g (result g f op true) out.slots := by
  let ty := fun i => layout g.records (g.ty i)
  have prove_ : Published g.records out.slots (aggregate g.records (row g f) ty op) :=
    fun _ e => positive (aggregate_sound st.facts ran e) pass
  have borrow : Published g.records out.slots (variants g.records (row g f) op) :=
    fun _ e => positive (variants_sound st.facts ran e).next pass
  have refs := sources reads
  have shape := types.1
  cases op <;> try contradiction
  case pack d ids =>
    operand_facts at refs
    have ok := can_pack refs
    have dst : ty d = .product (ids.map g.ty) := product_layout shape.2
    simp [aggregate, dst, ok, published_some] at prove_
    rw [pack_writes (.inl rfl)]
    apply Describes.realizes _ prove_
    exact (st.describes.clearMany ids).write (by rw [related_kind]; exact congrArg some dst.symm)
  case inject d tag ids =>
    operand_facts at refs
    have ok := can_pack refs
    obtain ⟨tags, fs, dst, idx, eq, fit⟩ := payload_layout forms shape.2
    change fs = ids.map g.ty at eq
    change ty d = .choice tags at dst
    rw [eq] at idx
    simp [aggregate, dst, fit tagsFit, idx, ok, published_some] at prove_
    rw [pack_writes (.inr ⟨tag,rfl⟩)]
    apply Describes.realizes _ prove_
    exact (st.describes.clearMany ids).write (by rw [related_kind]; exact congrArg some dst.symm)
  case unpack src ids =>
    operand_facts at refs
    have product := product_layout shape.2
    simp [aggregate, refs, product, Fact.kind, published_some] at prove_
    rw [unpack_writes (.inl rfl) (List.nodup_cons.mp shape.1).1]
    exact ((st.describes.takeRecord src ids).fields ids).realizes prove_
  case caseOf src tag ids borrowed =>
    obtain ⟨apart, unique⟩ := List.nodup_cons.mp shape.1
    obtain ⟨tags, fs, kind_, idx, eq, _⟩ := payload_layout forms shape.2
    cases borrowed
    · operand_facts at refs
      change fs = ids.map g.ty at eq
      change layout g.records (g.ty src) = .choice tags at kind_
      rw [eq] at idx
      simp [aggregate, refs, kind_, idx, Fact.kind, published_some] at prove_
      rw [unpack_writes (.inr ⟨tag,rfl⟩) apart]
      exact ((st.describes.clear src).fields ids).realizes prove_
    · operand_facts at refs
      obtain ⟨t, ty_, layout_⟩ := kind_
      change fs.map Ty.ref = ids.map g.ty at eq
      have size : ids.length = fs.length := by simpa using (congrArg List.length eq).symm
      have bounds := types.2.1
      operand_facts at bounds
      have clean : ids.all (fun i => Ownership.disposable g.records (row g f)[i]!) := by
        apply List.all_eq_true.mpr
        intro i mem
        have decl : g.ty i ∈ ids.map g.ty := List.mem_map_of_mem mem
        rw [← eq] at decl
        obtain ⟨_, _, ref⟩ := List.mem_map.mp decl
        exact row_disposable (by rw [st.width]; exact bounds.1 i mem) (by rw [← ref]; rfl)
      have srcType : layout g.records (g.ty src) = .reference t := by rw [ty_]; rfl
      simp [variants, refs, srcType, layout_, idx, Fact.kind, size, unique, clean, published_some] at borrow
      rw [borrowed_writes]
      rw [borrow_as_fields (rs := g.records), eq] at borrow
      exact (st.describes.fields ids).realizes borrow

end Vive.Core.Reference.Typed
