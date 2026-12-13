-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Scan.Test

/-! A passing word or group extends the matching prefix.
    A mismatched group narrows the search. A mismatched word
    locates the byte where the prefix ends. -/
namespace Vive.Core.Reference.Library.Bytes.Scan
open Adapter Order UTF8
variable {s : Mode} {h : Stage s}

private theorem plus (x : Point h) (a b : Term) :
    val x (a+b) = ((val x a).toNat+(val x b).toNat).toUInt64 := by
  change _ = UInt64.ofNat ((val x a).toNat+(val x b).toNat)
  rw [UInt64.ofNat_add,UInt64.ofNat_toNat,UInt64.ofNat_toNat]
  exact Formula.eval_add ..

private theorem next_ (x : Point h) (k : Stage s) (t : Term) (i : Nat)
    (eq : val x t=i.toUInt64) (run : k≠.enter) (safe : i≤s.stop x.r)
    (ok : k.fits (s.length x.r) i) (less : s.length x.r-i+k.cost<x.potential) :
    valid x (read x (more k t)) := by
  have fit := Nat.lt_of_le_of_lt (Nat.le_trans safe (s.limit x.r)) (s.sized x.r)
  change valid x (.next k t len)
  rw [valid,eq,UInt64.toNat_ofNat_of_lt' fit]
  exact ⟨rfl,run,safe,ok,less⟩

private theorem exhausted (x : Point h) (end_ : ¬x.i<s.length x.r) : valid x (read x (done len)) := by
  have := s.limit x.r
  have := x.before
  change (s.length x.r).toUInt64=(s.stop x.r).toUInt64
  congr 1; omega

private theorem checked (x : Point h) (b : Bool) (t : Tree (Jump s)) (wide : 8≤s.length x.r)
    (inside : x.offset b+8≤s.length x.r) (start : x.offset b≤x.i)
    (next : x.offset b+8≤s.stop x.r → valid x (read x t)) :
    valid x (read x (probe b t)) := by
  have safe := Nat.le_trans start x.before
  simp only [probe,branch,sameWord x inside safe]
  split
  · exact next (by assumption)
  · have delta := mismatch x inside safe (by omega)
    change val x (offset b+_) = _
    rw [plus,address x wide,delta,Nat.add_sub_of_le safe]

private theorem grouped (x : Point h) (k : Stage s) (run : h≠.enter) (go : k≠.enter)
    (ok : ∀ i, h.fits (s.length x.r) i) (next : k.fits (s.length x.r) x.i) (smaller : k.cost<h.cost) :
    valid x (read x (block h k)) := by
  have fall := next_ x k pos x.i rfl go x.before next (by unfold Point.potential; omega)
  simp only [block,branch,fits]; split
  · rename_i enough
    simp only [sameGroup x enough]; split
    · have nz : 0<h.size := by cases s <;> cases h <;> decide
      apply next_ x h _ (x.i+h.size) _ run (by assumption) (ok _) (by unfold Point.potential; omega)
      rw [plus,cursor,size_]
    · exact fall
  · exact fall

private theorem inspectASCII (x : Point (s:=.ascii) .enter) : valid x (read x (tree .enter)) := by
  have zero : x.i=0 := x.fits
  have go (k : Stage .ascii) (run : k≠.enter) (ok : k.fits x.r.len 0) : valid x (read x (more k 0)) := by
    apply next_ x k 0 0 rfl run (by omega) ok
    unfold Point.potential
    cases k <;> simp_all [Stage.cost]
  have tiny : truth x ⟨.lt,len,8⟩ ↔ x.r.len<8 := by rw [lt,length]; rfl
  have wide : truth x ⟨.le,64,len⟩ ↔ 64≤x.r.len := by rw [le,length]; rfl
  simp only [tree,first,short,branch,tiny,wide]; split
  · exact go .tiny (by decide) trivial
  split
  · exact go .probe (by decide) ⟨by assumption,rfl⟩
  · exact go .large (by decide) (by change 8≤x.r.len; omega)

private theorem inspectPair (x : Point (s:=.common) .enter) : valid x (read x (tree .enter)) := by
  have zero : x.i=0 := x.fits
  have begin_ (n : Term) (eq : val x n=x.r.p.common.toUInt64) : valid x (read x (more .start 0 n)) := by
    refine ⟨eq,by decide,Nat.zero_le _,rfl,?_⟩
    change x.r.p.common-0+4<x.r.p.common-x.i+5
    omega
  simp only [tree,first,branch,shorter]; split
  · apply begin_
    change x.r.p.left.length.toUInt64=x.r.p.common.toUInt64
    unfold Pair.common; rw [Nat.min_eq_left (by omega)]
  · apply begin_
    change x.r.p.right.length.toUInt64=x.r.p.common.toUInt64
    unfold Pair.common; rw [Nat.min_eq_right (by omega)]

private theorem byteASCII (x : Point (s:=.ascii) .tiny) : valid x (read x (tree .tiny)) := by
  have safe : x.i≤ASCII.stop x.r := x.before
  have high : truth x ⟨.le,128,.var (.byte false)⟩ ↔ 128≤(x.r.data x.i).toNat := by
    rw [le]; change 128≤(x.r.data x.i).toUInt64.toNat ↔ _; rw [UInt8.toNat_toUInt64]
  simp only [tree,each,branch,active_,high]; split
  · rename_i live
    split
    · rename_i marked
      have le : ASCII.stop x.r≤x.i := Nat.le_of_not_gt (fun lt => Nat.not_lt.mpr marked (ASCII.before lt))
      change x.i.toUInt64=(ASCII.stop x.r).toUInt64
      congr 1; omega
    · rename_i clean
      have lt : x.i<ASCII.stop x.r := by
        by_cases same : x.i=ASCII.stop x.r
        · rw [same] at clean live
          exact False.elim (clean (ASCII.atEnd live))
        · omega
      apply next_ x .tiny _ (x.i+1) _ (by decide) lt trivial (by unfold Point.potential; omega)
      rw [plus,cursor]; rfl
  · exact exhausted x (by assumption)

private theorem bytePair (x : Point (s:=.common) .tiny) : valid x (read x (tree .tiny)) := by
  have safe : x.i≤x.r.p.first := x.before
  simp only [tree,each,branch,active_,sameByte]; split
  · rename_i live
    split
    · rename_i eq
      have lt : x.i<x.r.p.first := by
        by_cases same : x.i=x.r.p.first
        · rw [same] at eq live; exact (x.r.p.differs live eq).elim
        · omega
      apply next_ x .tiny _ (x.i+1) _ (by decide) lt trivial (by unfold Point.potential; omega)
      rw [plus,cursor]; rfl
    · rename_i ne
      have le : x.r.p.first≤x.i := Nat.le_of_not_gt (fun lt => ne (x.r.p.before lt))
      change x.i.toUInt64=x.r.p.first.toUInt64
      congr 1; omega
  · exact exhausted x (by assumption)

theorem step (x : Point h) : valid x (read x (tree h)) := by
  have safe := x.before
  cases h with
  | enter => cases s <;> first | exact inspectASCII x | exact inspectPair x
  | tiny => cases s <;> first | exact byteASCII x | exact bytePair x
  | probe =>
    have ready : 64≤Mode.ascii.length x.r ∧ x.i%8=0 := x.fits
    simp only [tree,branch,ahead]; split
    · have wide : 8≤Mode.ascii.length x.r := by omega
      apply checked x false _ wide (by change x.i+8≤_; omega) (Nat.le_refl _)
      intro same
      apply next_ x .probe _ (x.i+8) _ (by decide) same (by unfold Stage.fits; omega)
        (by unfold Point.potential; omega)
      rw [plus,address x wide]; rfl
    · exact next_ x .large pos x.i rfl (by decide) safe (by change 8≤Mode.ascii.length x.r; omega)
        (by unfold Point.potential; simp [Stage.cost])
  | start =>
    have zero : x.i=0 := x.fits
    simp only [tree,branch,small]; split
    · exact next_ x .tiny 0 0 rfl (by decide) (Nat.zero_le _) trivial (by simp [Point.potential,Stage.cost,zero])
    · have wide : 8≤Mode.common.length x.r := by omega
      apply checked x false _ wide (by change x.i+8≤_; omega) (Nat.le_refl _)
      intro _
      exact next_ x .large pos x.i rfl (by decide) safe wide (by simp [Point.potential,Stage.cost])
  | large => exact grouped x .medium (by simp [Stage.cost]) (by simp [Stage.cost]) (fun _ => x.fits) x.fits (by simp [Stage.cost])
  | medium => exact grouped x .tail (by simp [Stage.cost]) (by simp [Stage.cost]) (fun _ => x.fits) x.fits (by simp [Stage.cost])
  | tail =>
    have wide : 8≤s.length x.r := x.fits
    have loop (b : Bool) (inside : x.offset b+8≤s.length x.r) (lo : x.offset b≤x.i) (lt : x.i<x.offset b+8) :
        valid x (read x (probe b (more .tail (offset b+8)))) := by
      apply checked x b _ wide inside lo; intro same
      apply next_ x .tail _ (x.offset b+8) _ (by simp [Stage.cost]) same wide (by unfold Point.potential; omega)
      rw [plus,address x wide]; rfl
    simp only [tree,branch,active_,front_ x wide]; split
    · split
      · apply loop false <;> simp only [Point.offset,Bool.false_eq_true,↓reduceIte] <;> omega
      · apply loop true <;> simp only [Point.offset,↓reduceIte] <;> omega
    · exact exhausted x (by assumption)

end Vive.Core.Reference.Library.Bytes.Scan
