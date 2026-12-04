-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Compare

/-! Binary search within a sorted bucket retains an index of
    the requested spelling until a midpoint compares equal. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
open Packing (before)

theorem precedes {bs : List Entry} {j k : Nat} (order : bs.Pairwise (fun a b => before a b))
    (a : bs[j]? = some x) (b : bs[k]? = some y) (le : j ≤ k) : before x y := by
  obtain ⟨jj,rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨kk,rfl⟩ := List.getElem?_eq_some_iff.mp b
  rcases Nat.eq_or_lt_of_le le with same | lt
  · subst k
    simp [before,Std.ReflOrd.compare_self]
  · exact List.pairwise_iff_getElem.mp order j k jj kk lt

structure Indexed (t : Image) (xs : List UInt8) (start : Nat) (bs : List Entry) : Prop where
  entry : ∀ {j : Nat} {e}, bs[j]? = some e →
    probe t xs (start+j) = some (compare (key xs) e.key) ∧ t.tags[start+j]? = some e.tag.toUInt64
  order : bs.Pairwise (fun a b => before a b)

theorem Indexed.pivot (s : Indexed t xs p bs) (lo : p ≤ i) (hi : i < p+bs.length) :
    ∃ y, bs[i-p]? = some y ∧ probe t xs i = some (compare (key xs) y.key) ∧ t.tags[i]? = some y.tag.toUInt64 := by
  have fit : i-p < bs.length := by omega
  have at_ := List.getElem?_eq_getElem fit
  refine ⟨_,at_,?_⟩
  simpa only [show p+(i-p) = i by omega] using s.entry at_

theorem Indexed.bisect (s : Indexed t xs p bs) (tagged : ∀ y ∈ bs, y.key = key xs → y.tag = tag_)
    (found : bs[j]? = some x) (eq : x.key = key xs)
    (low : p ≤ lo) (a : lo ≤ p+j) (b : p+j < hi) (high : hi ≤ p+bs.length) :
    search t xs lo hi = some tag_.toUInt64 := by
  induction lo,hi using search.induct t xs with
  | case1 lo hi ok mid hit =>
    obtain ⟨y,at_,cmp,value⟩ := s.pivot (i:=mid) (by omega) (by omega)
    have same : y.key = key xs := (Std.LawfulEqOrd.eq_of_compare (Option.some.inj (cmp.symm.trans hit))).symm
    rw [search,if_pos ok]
    dsimp only
    rw [hit]
    rw [tagged _ (List.mem_of_getElem? at_) same] at value
    exact value
  | case2 lo hi ok mid hit ih =>
    obtain ⟨y,at_,cmp,_⟩ := s.pivot (i:=mid) (by omega) (by omega)
    have lt : compare x.key y.key = .lt := by rw [eq]; exact Option.some.inj (cmp.symm.trans hit)
    have left : p+j < mid := by
      apply Classical.byContradiction; intro bad
      exact not_less (precedes s.order at_ found (by omega)) lt
    rw [search,if_pos ok]
    dsimp only
    rw [hit]
    exact ih low a left (by omega)
  | case3 lo hi ok mid hit ih =>
    obtain ⟨y,at_,cmp,_⟩ := s.pivot (i:=mid) (by omega) (by omega)
    have gt : compare x.key y.key = .gt := by rw [eq]; exact Option.some.inj (cmp.symm.trans hit)
    have right : mid < p+j := by
      apply Classical.byContradiction; intro bad
      exact not_greater (precedes s.order found at_ (by omega)) gt
    rw [search,if_pos ok]
    dsimp only
    rw [hit]
    exact ih (by omega) (by omega) b high
  | case4 lo hi ok mid hit =>
    obtain ⟨_,_,cmp,_⟩ := s.pivot (i:=mid) (by omega) (by omega)
    rw [hit] at cmp
    contradiction
  | case5 => omega

theorem Indexed.search (s : Indexed t xs p bs) (tagged : ∀ y ∈ bs, y.key = key xs → y.tag = tag_)
    (mem : x ∈ bs) (eq : x.key = key xs) :
    Lookup.search t xs p (p+bs.length) = some tag_.toUInt64 := by
  obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp mem
  have fit := (List.getElem?_eq_some_iff.mp found).1
  exact s.bisect tagged found eq (by omega) (by omega) (by omega) (by omega)

end ViveProofs.Codes.Lookup.Producer
