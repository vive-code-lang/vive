-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.ASCII.Plan

/-! Every successful step consumes a known ASCII prefix or
    enters a smaller group. A hit returns the first marked byte. -/
namespace Vive.Core.Reference.Library.UTF8.ASCII
open Adapter

private theorem plus (x : Point h) (a b : Term) :
    val x (a+b) = ((val x a).toNat+(val x b).toNat).toUInt64 := by
  change _ = UInt64.ofNat ((val x a).toNat+(val x b).toNat)
  rw [UInt64.ofNat_add,UInt64.ofNat_toNat,UInt64.ofNat_toNat]
  exact Formula.eval_add ..

private theorem next_ (x : Point h) (k : Stage) (t : Term) (i : Nat)
    (eq : val x t=i.toUInt64) (run : k ≠ .enter) (safe : i≤stop x.r)
    (ok : k.fits x.r.len i) (less : x.r.len-i+k.cost<x.potential) :
    valid x (read x (more k t)) := by
  have lt : i<2^64 := Nat.lt_of_le_of_lt (Nat.le_trans safe (limit x.r)) x.r.sized
  change valid x (.next k t)
  rw [valid,eq,UInt64.toNat_ofNat_of_lt' lt]
  exact ⟨run,safe,ok,less⟩

private theorem exhausted (x : Point h) (end_ : ¬x.i<x.r.len) : valid x (read x (done len)) := by
  have := limit x.r
  have := x.prefix_
  change x.r.len.toUInt64=(stop x.r).toUInt64
  congr 1; omega

private theorem clears (x : Point h) (m) :
    truth x ⟨.eq,mask m,0⟩ ↔ fields x m &&& Bytes.Lanes.high=0 := beq_iff_eq

private theorem probed (x : Point h) (b : Bool) (run : h≠.enter) (wide : 8≤x.r.len)
    (fits_ : x.offset b+8≤x.r.len) (lo : x.offset b≤x.i) (progress : x.i<x.offset b+8)
    (ok : h.fits x.r.len (x.offset b+8)) : valid x (read x (probe h b)) := by
  have safe := Nat.le_trans lo x.prefix_
  have same : truth x ⟨.eq,mask (.probe b),0⟩ ↔ x.offset b+8≤stop x.r := by
    rw [clears,fields,wordClear,span fits_ safe]
  simp only [probe,branch,same]
  split
  · rename_i clean
    apply next_ x h _ (x.offset b+8) _ run clean ok (by unfold Point.potential; omega)
    rw [plus,address x wide]; rfl
  · rename_i hit
    have delta : (val x (Formula.zeros .low (mask (.probe b)) >>> 3)).toNat = stop x.r-x.offset b :=
      (Endian.shifting (n:=3) (by decide) _).trans (wordHit x.r _ fits_ safe (by omega))
    change val x (offset b+_) = _
    rw [plus,address x wide,delta,Nat.add_sub_of_le safe]

private theorem grouped (x : Point h) (next : Stage) (run : h≠.enter) (go : next≠.enter)
    (ok : ∀ i, h.fits x.r.len i) (nextOk : next.fits x.r.len x.i) (smaller : next.cost<h.cost) :
    valid x (read x (block h next)) := by
  have fall := next_ x next pos x.i rfl go x.prefix_ nextOk (by unfold Point.potential; omega)
  simp only [block,branch,fits]; split
  · rename_i enough
    have same : truth x ⟨.eq,mask .block,0⟩ ↔ x.i+8*h.words≤stop x.r := by
      rw [clears,fields,foldClear,span enough x.prefix_]
    simp only [same]; split
    · rename_i clean
      have nz : 0<h.words := by cases h <;> decide
      apply next_ x h _ (x.i+8*h.words) _ run clean (ok _) (by unfold Point.potential; omega)
      rw [plus,cursor,groupBytes]
    · exact fall
  · exact fall

theorem step (x : Point h) : valid x (read x (tree h)) := by
  have safe := x.prefix_
  cases h with
  | enter =>
    have zero : x.i=0 := x.fits
    have go (k : Stage) (run : k≠.enter) (ok : k.fits x.r.len 0) : valid x (read x (more k 0)) := by
      apply next_ x k 0 0 rfl run (by omega) ok
      unfold Point.potential
      cases k <;> simp_all [Stage.cost]
    have tiny : truth x ⟨.lt,len,8⟩ ↔ x.r.len<8 := by rw [lt,length]; rfl
    have wide : truth x ⟨.le,64,len⟩ ↔ 64≤x.r.len := by rw [le,length]; rfl
    simp only [tree,branch,tiny,wide]; split
    · exact go .tiny (by decide) trivial
    split
    · exact go .probe (by decide) ⟨by assumption,rfl⟩
    · exact go .large (by decide) (by change 8≤x.r.len; omega)
  | tiny =>
    have high : truth x ⟨.le,128,.var .byte⟩ ↔ 128≤(x.r.data x.i).toNat := by
      rw [le]; change 128≤(x.r.data x.i).toUInt64.toNat ↔ _; rw [UInt8.toNat_toUInt64]
    simp only [tree,branch,active_,high]; split
    · rename_i live
      split
      · rename_i marked
        have le : stop x.r≤x.i := Nat.le_of_not_gt (fun lt => Nat.not_lt.mpr marked (before lt))
        change x.i.toUInt64=(stop x.r).toUInt64
        congr 1; omega
      · rename_i clean
        have lt : x.i<stop x.r := by
          by_cases same : x.i=stop x.r
          · rw [same] at clean live
            exact False.elim (clean (atEnd live))
          · omega
        apply next_ x .tiny _ (x.i+1) _ (by decide) lt trivial (by unfold Point.potential; omega)
        rw [plus,cursor]; rfl
    · exact exhausted x (by assumption)
  | probe =>
    have ready : 64≤x.r.len ∧ x.i%8=0 := x.fits
    simp only [tree,branch,ahead]; split
    · apply probed x false (by decide) (by omega)
      all_goals simp only [Point.offset,Bool.false_eq_true,↓reduceIte,Stage.fits]; omega
    · exact next_ x .large pos x.i rfl (by decide) safe (by change 8≤x.r.len; omega)
        (by unfold Point.potential; simp [Stage.cost])
  | large => exact grouped x .medium (by decide) (by decide) (fun _ => x.fits) x.fits (by decide)
  | medium => exact grouped x .tail (by decide) (by decide) (fun _ => x.fits) x.fits (by decide)
  | tail =>
    have wide : 8≤x.r.len := x.fits
    simp only [tree,branch,active_,front_ x wide]; split
    · split
      · apply probed x false (by decide) wide
        all_goals simp only [Point.offset,Bool.false_eq_true,↓reduceIte,Stage.fits]; omega
      · apply probed x true (by decide) wide
        all_goals simp only [Point.offset,↓reduceIte,Stage.fits]; omega
    · exact exhausted x (by assumption)

end Vive.Core.Reference.Library.UTF8.ASCII
