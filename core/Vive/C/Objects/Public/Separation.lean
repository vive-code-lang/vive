-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Public.Frame

namespace Vive.C.Objects.Public
open Views (Region)
open Machine (Bases)
variable {args : Arguments} {ps : List Shape} {i j : Nat} {d : Position} {base : Bases}

theorem member (hit : ps[i]? = some s) (name : s.region i = some r) : r ∈ regions ps :=
  List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr hit,name⟩

theorem narrow (t : Storage) : t.width < 2^64 := by
  cases t with
  | flag => decide
  | integer r =>
    obtain ⟨b,w⟩ := r
    cases b <;> cases w <;> decide

private theorem Admitted.bound (ok : Admitted ps args base) (i : Nat) : amount ps args i < 2^64 := by
  by_cases span : (param ps i).input
  · exact (ok.1 i span).1
  rw [amount,if_neg span,Nat.one_mul]
  cases h : param ps i with
  | span | reference => simp [h,Shape.input] at span
  | number => simp [Shape.stride]
  | result ty => exact narrow ty

/-- Two admitted ranges, one writable, cannot refer to the same byte of
    any allocation. Its address is unique even for modular base addition. -/
theorem Admitted.apart (ok : Admitted ps args base)
    (left : Region.view i true ∈ regions ps) (right : Region.view j edit ∈ regions ps)
    (diff : Region.view i true ≠ Region.view j edit) (r k : Nat) :
    args[i]!.pointer.covers (amount ps args i) r k → ¬args[j]!.pointer.covers (amount ps args j) r k := by
  have spans := ok.2
  rw [pair left right diff] at spans
  let a := addresses ps args base
  have point (i : Nat) (mode : Bool) (hit : Region.view i mode ∈ regions ps)
      (byte : args[i]!.pointer.covers (amount ps args i) r k) :
      ∃ x < ((Region.view i mode).range a).size.toNat, (address args base i).toNat+x = ((base r).toNat+k)%2^64 := by
    obtain ⟨eq,lo,hi⟩ := byte
    let x := k-args[i]!.pointer.offset.toNat
    have inside : x < ((Region.view i mode).range a).size.toNat := by
      change x < amount ps args i % 2^64
      rw [Nat.mod_eq_of_lt (ok.bound i)]; omega
    refine ⟨x,inside,?_⟩
    have small : (address args base i).toNat+x < 2^64 := by
      rcases spans.fits _ hit with empty|⟨_,limit⟩
      · rw [empty] at inside; cases inside
      · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) limit
    simp only [address,Pointer.address,←eq,UInt64.toNat_add] at small ⊢
    omega
  intro px py
  obtain ⟨x,hx,ex⟩ := point i true left px
  obtain ⟨y,hy,ey⟩ := point j edit right py
  exact spans.address_ne left right diff rfl x y hx hy (ex.trans ey.symm)

private theorem destinationWidth (hit : d ∈ destinations ps) : amount ps args d.1 = d.2.width := by
  simp [amount,param,destination_iff.mp hit,Shape.stride,Shape.input]

private theorem separated (ok : Admitted ps args base) (dst : d ∈ destinations ps)
    (region_ : Region.view i edit ∈ regions ps) (diff : d.1 ≠ i) (lt : j < amount ps args i) :
    ¬args[d.1]!.pointer.covers d.2.width args[i]!.pointer.region (args[i]!.pointer.offset.toNat+j) := by
  have has : Region.view d.1 true ∈ regions ps := member (destination_iff.mp dst) rfl
  have ne : Region.view d.1 true ≠ Region.view i edit := fun h => diff (Region.view.inj h).1
  rw [←destinationWidth (args := args) dst]
  intro hit
  exact ok.apart has region_ ne _ _ hit ⟨rfl,by omega,by omega⟩

theorem Admitted.distinct (ok : Admitted ps args base) :
    Separate args (destinations ps) := by
  intro d hd b hb ne j lt
  have loc : ps[d.1]? = some (.result d.2) := destination_iff.mp hd
  have other : ps[b.1]? = some (.result b.2) := destination_iff.mp hb
  have diff : b.1 ≠ d.1 := by
    intro eq
    rw [eq] at other
    exact ne (Prod.ext eq.symm (Shape.result.inj (Option.some.inj (loc.symm.trans other))))
  exact separated ok hb (member (r := Region.view d.1 true) loc rfl) diff (by rwa [destinationWidth hd])

/-- Every byte of an input, including a mutable view, lies outside
    the result locations. They may share a single underlying region. -/
theorem Admitted.input (ok : Admitted ps args base)
    (hit : ps[i]? = some shape) (lt : j < amount ps args i) (input : shape.input := by rfl) :
    Outside args (destinations ps) args[i]!.pointer.region (args[i]!.pointer.offset.toNat+j) := by
  intro d mem
  have dst : ps[d.1]? = some (.result d.2) := destination_iff.mp mem
  have diff : d.1 ≠ i := by intro eq; rw [eq,hit] at dst; cases dst; contradiction
  obtain ⟨edit,mode⟩ : ∃ edit, shape.region i = some (.view i edit) := by
    cases shape <;> simp_all [Shape.input,Shape.region]
  exact separated ok mem (member hit mode) diff lt

end Vive.C.Objects.Public
