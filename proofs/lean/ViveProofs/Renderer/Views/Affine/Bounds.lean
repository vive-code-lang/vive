-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Affine.Guard
import ViveProofs.Renderer.Views.Affine.Formula

/-! The preheader separately establishes room for the width,
    the origin and the largest stride. Its unsigned subtractions
    are exact when these clauses hold. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine
open Workers (WordVal)
variable {g : Guard} {vars : Vars} {base s : Slots} {n i : UInt64}
variable {r : C.Views.Affine.Span} {f : Form}
variable (ok : Active g vars base n)
include ok

private theorem baseAt (read : extent r.toExtent vars base = some len) (hit : Base g vars r key) :
    ∃ v, C.Views.Affine.origin r.base vars base = some v ∧ v.toNat = sourceAt base key ∧ v ≤ len-r.minimum := by
  unfold Base at hit
  cases e : r.base <;> cases key <;> simp only [e] at hit
  · exact ⟨0,by simp [C.Views.Affine.origin,e],rfl,UInt64.zero_le⟩
  · rename_i place j
    obtain ⟨member,home⟩ := hit
    have seen := ok.known _ member
    change (Term.base r.toExtent place).run vars base n = some true at seen
    obtain ⟨v,found,tail⟩ := Option.bind_eq_some.mp seen
    refine ⟨v,?_,?_,?_⟩
    · simpa [C.Views.Affine.origin,e] using found
    · have pos : readWord base j = some v := by simpa [Key.get,home] using found
      simp [sourceAt,pos]
    · simpa [read] using tail

private theorem range_ (active : i.toNat < n.toNat) (atSpan : Term.travel r ∈ g.spans)
    (known : Envelope g vars f view size (.travel r)) :
    ∃ len, (Key.length view).get vars base = some len ∧ natural f base i + size ≤ len.toNat := by
  obtain ⟨rfl,im,ib,div,scale,width⟩ := known
  have first := ok.known _ im
  obtain ⟨len,read,low⟩ := Option.bind_eq_some.mp first
  have floor : r.minimum ≤ len := by simpa using low
  obtain ⟨v,v_,same,base_⟩ := baseAt ok read ib
  have test := ok.known _ atSpan
  have cmp : (n-1)/r.divisor ≤ ((len-r.minimum)-v)/r.step := by simpa [Term.run,read,v_] using test
  have prior : (1 : UInt64) ≤ n := UInt64.le_iff_toNat_le.mpr (by change 1 ≤ _; omega)
  have cut := UInt64.toNat_sub_of_le _ _ floor
  have room := UInt64.toNat_sub_of_le _ _ base_
  have count := UInt64.toNat_sub_of_le _ _ prior
  have le := UInt64.le_iff_toNat_le.mp cmp
  rw [UInt64.toNat_div,UInt64.toNat_div,room,cut,count,UInt64.toNat_one] at le
  let left := len.toNat-r.minimum.toNat-v.toNat
  have prefix_ : i.toNat / f.divisor ≤ (n.toNat-1) / r.divisor.toNat := by
    rw [←div]
    by_cases empty : f.divisor = 0
    · simp [empty]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans (Nat.div_mul_le_self i.toNat f.divisor) (by omega))
  have extent_ : i.toNat / f.divisor * f.step ≤ left := calc
    i.toNat / f.divisor * f.step ≤ i.toNat / f.divisor * r.step.toNat := Nat.mul_le_mul_left _ scale
    _ ≤ ((n.toNat-1)/r.divisor.toNat)*r.step.toNat := Nat.mul_le_mul_right _ prefix_
    _ ≤ left / r.step.toNat * r.step.toNat := Nat.mul_le_mul_right _ le
    _ ≤ left := Nat.div_mul_le_self ..
  refine ⟨len,read,?_⟩
  have a := UInt64.le_iff_toNat_le.mp floor
  have b := UInt64.le_iff_toNat_le.mp base_
  unfold natural
  rw [←same]
  omega

theorem fit (stable : Stable g vars base s) (active : i.toNat < n.toNat) (env_ : Holds env base s i)
    (span : Covers g vars env view expr size) :
    ∃ loc len, WordVal (lookup vars s) expr loc ∧ WordVal (lookup vars s) (extentExpr view) len ∧ loc.toNat + size ≤ len.toNat := by
  unfold C.Views.Affine.Covers at span
  cases h : analyze vars env expr <;> simp only [h] at span
  · rename_i f
    obtain ⟨term,memb,envelope⟩ := span
    cases term <;> try contradiction
    rename_i r
    obtain ⟨len,value,bound⟩ := range_ ok active memb envelope
    have key : Key.length view ∈ g.kept := by
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      exact ⟨.travel r,memb,by simp [Term.keys,envelope.1]⟩
    rw [←stable _ key] at value
    obtain ⟨desc,view_,eq⟩ := Option.map_eq_some'.mp value
    have q := sizeField view_
    rw [eq] at q
    refine ⟨_,len,analyzed env_ h,q,?_⟩
    have room : len.toNat < UInt64.size := len.toNat_lt
    have word : (denotes f base i).toNat = natural f base i := UInt64.toNat_ofNat_of_lt' (by omega)
    rw [word]
    exact bound

end ViveProofs.Renderer.Views.Affine
