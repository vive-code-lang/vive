-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Contracts.Typed

/-! For a nonempty representable variant table, a concrete tag
    selects exactly one payload and its zero padding. -/
namespace ViveProofs.Surface.Layout.Contracts
open Vive.Surface Vive.Surface.Layout
open Vive.Surface.Package (ranges)
open Vive.Surface.Package.WordRanges (Guards Rows limits interval zero bound pad)
open Vive.Compiler.Package (WordContract)

theorem tag_iff {size : Nat} (nonempty : 0 < size) (small : size ≤ 2^64) (tag : word v off = some w) :
    Number v off 0 (Int.ofNat (size-1)) ↔ w.toNat < size := by
  change Number v off 0 (↑(size-1) : Int) ↔ _
  rw [number_iff tag (by omega) (by omega) (by omega)]
  constructor
  · rintro ⟨x,lo,hi,bits⟩
    omega
  · intro fits
    exact ⟨w.toNat,by omega,by omega,by omega⟩

private theorem ordinal {i : Nat} (hit : (arms e t)[i]? = some a) : a.ordinal = i := by
  rw [Positions.arm_at] at hit
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp hit
  rfl

private theorem chosen {i : Nat} (tag : word v off = some w) (hit : (arms e t)[i]? = some a)
    (small : (arms e t).size ≤ 2^64) : word v off = some a.ordinal.toUInt64 ↔ w.toNat = i := by
  have fits : i < 2^64 := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hit).choose small
  rw [ordinal hit,tag,Option.some.injEq,←UInt64.toNat_inj,show i.toUInt64.toNat = i % 2^64 from rfl,Nat.mod_eq_of_lt fits]

/-- A present tag selects one declaration by ordinal. The checked
    words of that arm and its zero padding suffice for acceptance. -/
theorem selected_iff (shape : form e t = .tagged as) (tag : word v off = some w)
    (live : 0 < as.size) (small : as.size ≤ 2^64) :
    Checked e v t off ↔ ∃ arm, as[w.toNat]? = some arm ∧
      FieldsHold (Checked e v) arm.fields off ∧ Blank v off arm.width (span as) := by
  obtain ⟨_,_,_,rfl⟩ := tagged_form shape
  rw [checked_iff,shape,Contents,tag_iff live small tag]
  constructor
  · rintro ⟨bound,all⟩
    let a := (arms e t)[w.toNat]
    have loc : (arms e t)[w.toNat]? = some a := Array.getElem?_eq_some_iff.mpr ⟨bound,rfl⟩
    exact ⟨a,loc,all a (Array.mem_of_getElem? loc) ((chosen tag loc small).mpr rfl)⟩
  · rintro ⟨a,loc,checks⟩
    refine ⟨(Array.getElem?_eq_some_iff.mp loc).choose,?_⟩
    intro other mem match_
    obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
    have same := (chosen tag hit small).mp match_
    rw [←same,loc] at hit
    cases Option.some.inj hit
    exact checks

end ViveProofs.Surface.Layout.Contracts
