-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical.Roles

/-!
# Products and variants in a typed physical value

A product exposes its fields in declaration order. A variant
includes its stored tag and the fields of the indicated case.
Its length is the active payload width plus one.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical

open Core Reference
open FrameOccupancy.Composition (Layout Shaped layout Inputs)


abbrev Describe := Core.Ty → Place → Format Place

def Correct (rs : List Core.Record) (read : Place → Option Value) (θ : Nominal) (describe : Describe) :=
  ∀ t at_ v, read at_ = some v → Shaped rs (layout rs t) v → Format.holds (describe t at_) θ read

def parts (describe : Describe) (base : Place) (start : Nat) (ts : List Core.Ty) : Format Place :=
  ts.zipIdx.foldr (fun (t,i) rest => (describe t (.field base (start+i))).both rest) [[]]

private theorem combine {read : Place → Option Value} {xs : List α} {f : α → Format Place}
    (h : ∀ z ∈ xs, (f z).holds θ read) : Format.holds (xs.foldr (fun z tail => (f z).both tail) [[]]) θ read := by
  induction xs with
  | nil => exact ⟨[],.head _,by simp [Clause.holds]⟩
  | cons a rest ih =>
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp h
    exact (Format.both_iff _ _).mpr ⟨here,ih later⟩

private theorem parts_hold {vs : List Value} (correct : Correct rs (Place.read s) θ describe)
    (get : ∀ i, Place.read s (.field base (start+i)) = vs[i]?)
    (size : ts.length = vs.length) (fields : ∀ t v, (t,v) ∈ ts.zip vs → Shaped rs (layout rs t) v) :
    (parts describe base start ts).holds θ (Place.read s) := by
  unfold parts
  apply combine
  rintro ⟨t,i⟩ hit
  have lookup : ts[i]? = some t := List.mem_zipIdx_iff_getElem?.mp hit
  obtain ⟨idx,rfl⟩ := List.getElem?_eq_some_iff.mp lookup
  have ok : i < vs.length := size ▸ idx
  have pair : (ts[i],vs[i]) ∈ ts.zip vs := by
    apply List.mem_of_getElem? (i := i)
    rw [getElem?_pos _ _ (by rw [List.length_zip]; omega),List.getElem_zip]
  exact correct _ _ _ ((get i).trans (getElem?_pos vs i ok)) (fields _ _ pair)

def product (describe : Describe) (base : Place) (ts : List Core.Ty) :=
  (Format.only base (.packed ts.length)).both (parts describe base 0 ts)

theorem product_hold (correct : Correct rs (Place.read s) θ describe) (read_ : Place.read s base = some v)
    (shape : Shaped rs (.product ts) v) : (product describe base ts).holds θ (Place.read s) := by
  cases shape with
  | product size fields =>
    simp only [product,Format.both_iff,Format.only_iff]
    exact ⟨⟨_,read_,size.symm⟩,parts_hold correct (by simp [Place.read,read_,fieldAt]) size fields⟩

def branch (describe : Describe) (base : Place) (i : Nat) (ts : List Core.Ty) : Format Place :=
  let header := Format.only base (.packed (ts.length+1))
  let tag := Format.only (.field base 0) (.word (.fixed i.toUInt64))
  header.both (tag.both (parts describe base 1 ts))

def variants (describe : Describe) (base : Place) (tags : List (List Core.Ty)) :=
  tags.zipIdx.flatMap (fun (ts,i) => branch describe base i ts)

private theorem branch_hold {tag : UInt64} (correct : Correct rs (Place.read s) θ describe)
    (read_ : Place.read s base = some (.record (.word tag :: vs))) (shape : Shaped rs (.product ts) (.record vs)) :
    (branch describe base tag.toNat ts).holds θ (Place.read s) := by
  cases shape with
  | product size fields =>
    simp only [branch,Format.both_iff,Format.only_iff]
    refine ⟨⟨_,read_,by simp [size]⟩,⟨tag,by simp [Place.read,read_,fieldAt],?_⟩,?_⟩
    · simp [Lexical.Domain.contains,Domain.fixed,Domain.value,Domain.lower,Domain.upper,Domain.offset,Domain.number]
    · exact parts_hold correct (by simp [Place.read,read_,fieldAt,Nat.add_comm]) size fields

theorem variants_hold (correct : Correct rs (Place.read s) θ describe) (read_ : Place.read s base = some v)
    (shape : Shaped rs (.choice tags) v) : Format.holds (variants describe base tags) θ (Place.read s) := by
  cases shape with
  | choice active fields =>
    obtain ⟨row,member,h⟩ := branch_hold correct read_ fields
    exact ⟨row,List.mem_flatMap.mpr ⟨(_, _),List.mem_zipIdx_iff_getElem?.mpr active,member⟩,h⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical
