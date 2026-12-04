-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Public.Frame

namespace Vive.C.Objects.Public
open Views (Region)
open Machine (Bases)
variable {args : Arguments} {ps : List Shape} {i j : Nat} {d : Position} {base : Bases}

theorem member (hit : ps[i]? = some s) (name : s.region i = some r) : r ∈ regions ps :=
  List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr hit,name⟩

def representable (args : Arguments) (base : Bases) (i : Nat) :=
  (base args[i]!.pointer.region).toNat + args[i]!.pointer.offset.toNat < 2^64

theorem address_value (ok : representable args base i) :
    (address args base i).toNat = (base args[i]!.pointer.region).toNat + args[i]!.pointer.offset.toNat := by
  rw [address,Pointer.address,UInt64.toNat_add,Nat.mod_eq_of_lt ok]

theorem narrow (t : Storage) : t.width < 2^64 := by
  cases t with
  | flag => decide
  | integer r =>
    obtain ⟨b,w⟩ := r
    cases b <;> cases w <;> decide

private theorem physical (fit : Writable (destinations ps) args base m) (hit : d ∈ destinations ps) :
    representable args base d.1 ∧ amount ps args d.1 = d.2.width := by
  obtain ⟨p,loc,ok⟩ := fit d hit
  have item : args[d.1]! = .result p := by simp [getElem!_def,loc]
  have dst : ps[d.1]? = some (.result d.2) := destination_iff.mp hit
  constructor
  · simpa [representable,item,Binding.pointer] using ok.1
  · simp [amount,param,dst,Shape.stride,item,Binding.count]

private theorem separated (ok : Admitted ps args base) (fit : Writable (destinations ps) args base m)
    (dst : d ∈ destinations ps) (region_ : Region.view i edit ∈ regions ps) (diff : d.1 ≠ i)
    (length : amount ps args i < 2^64) (lt : j < amount ps args i) :
    ¬args[d.1]!.pointer.covers d.2.width args[i]!.pointer.region (args[i]!.pointer.offset.toNat+j) := by
  obtain ⟨out,one⟩ := physical fit dst
  have has : Region.view d.1 true ∈ regions ps := member (destination_iff.mp dst) rfl
  have ne : Region.view d.1 true ≠ Region.view i edit := by rintro eq; exact diff (Region.view.inj eq).1
  have ranges := ok.2
  rw [pair has region_ ne] at ranges
  intro ⟨same,lo,hi⟩
  let k := args[i]!.pointer.offset.toNat+j-args[d.1]!.pointer.offset.toNat
  have a : k < ((Region.view d.1 true).range (addresses ps args base)).size.toNat := by
    change k < amount ps args d.1 % 2^64
    rw [one,Nat.mod_eq_of_lt (narrow d.2)]; omega
  have b : j < ((Region.view i edit).range (addresses ps args base)).size.toNat := by
    change j < amount ps args i % 2^64
    rw [Nat.mod_eq_of_lt length]; exact lt
  have small : (address args base d.1).toNat+k < 2^64 := by
    rcases ranges.fits _ has with empty|⟨_,limit⟩
    · rw [empty] at a; cases a
    · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left a _) limit
  have ptr : representable args base i := by
    rw [address_value out] at small
    unfold representable
    rw [same]; omega
  have ne := ranges.address_ne has region_ ne rfl k j a b
  change (address args base d.1).toNat+k ≠ (address args base i).toNat+j at ne
  rw [address_value out,address_value ptr,same] at ne
  omega

theorem Admitted.distinct (ok : Admitted ps args base) (fit : Writable (destinations ps) args base m) :
    Separate args (destinations ps) := by
  intro d hd b hb ne j lt
  have loc : ps[d.1]? = some (.result d.2) := destination_iff.mp hd
  have other : ps[b.1]? = some (.result b.2) := destination_iff.mp hb
  obtain ⟨_,size⟩ := physical fit hd
  have diff : b.1 ≠ d.1 := by
    intro eq
    rw [eq] at other
    exact ne (Prod.ext eq.symm (Shape.result.inj (Option.some.inj (loc.symm.trans other))))
  exact separated ok fit hb (member (r := Region.view d.1 true) loc rfl) diff (by rw [size]; exact narrow _) (by rwa [size])

/-- Every byte of an input, including a mutable view, lies outside
    the result locations. They may share a single underlying region. -/
theorem Admitted.input (ok : Admitted ps args base) (fit : Writable (destinations ps) args base m)
    (hit : ps[i]? = some (.span edit ty width align))
    (lt : j < amount ps args i) :
    Outside args (destinations ps) args[i]!.pointer.region (args[i]!.pointer.offset.toNat+j) := by
  have length := (ok.1 i (by simp [param,hit,Shape.input])).1
  intro d mem
  have dst : ps[d.1]? = some (.result d.2) := destination_iff.mp mem
  have diff : d.1 ≠ i := by intro eq; rw [eq,hit] at dst; cases dst
  exact separated ok fit mem (member (r := Region.view i edit) hit rfl) diff length lt

end Vive.C.Objects.Public
