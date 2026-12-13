-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerKey.Fold

/-! Compare lengths and then the remaining pairs of elements. Different
    owner identities may name keys with the same contents. -/
namespace Vive.Core.Reference.Library.OwnerKey
open Machine
def Key.same (x y : Key) := decide (x.cells.toList = y.cells.toList)
theorem Key.same_of_match {x y k : Key} (left : x.same k) (right : y.same k) : x.same y := by
  have e : x.cells.toList=k.cells.toList := of_decide_eq_true left
  have f : y.cells.toList=k.cells.toList := of_decide_eq_true right
  exact decide_eq_true (e.trans f.symm)

theorem Key.same_hash {x y : Key} (h : x.same y) : x.hash=y.hash := by
  have e : x.cells.toList=y.cells.toList := of_decide_eq_true h
  have size : x.cells.size=y.cells.size := by simpa using congrArg List.length e
  simp only [hash,fold,e,size]

namespace Equal
private def code : List Instr :=
  [.step (.len 3 0) 1 1,.step (.len 4 1) 2 2,
   .step (.cmp .eq (.reg 3) (.reg 4)) 3 12,.step (.set 7 (.lit 0)) 4 4,
   .step (.cmp .lt (.reg 7) (.reg 3)) 5 10,
   .step (.load 5 0 (.reg 7)) 6 12,.step (.load 6 1 (.reg 7)) 7 12,
   .step (.cmp .eq (.reg 5) (.reg 6)) 8 12,.step (.bin .add 7 (.reg 7) (.lit 1)) 9 9,
   .jump 4,.step (.set 2 (.lit 1)) 11 11,.ret true,
   .step (.set 2 (.lit 0)) 13 13,.ret true]
abbrev Certificate (q : CheckedProc) := Body q code 5
def certify? [DecidableEq Instr] (q : CheckedProc) := body? q code 5
def args (x y : Key) (w : UInt64) := #[some x.view,some y.view,word w]
private def slots (x y : Key) (w : UInt64) (a b i : Option Value) : Slots :=
  #[some x.view,some y.view,word w,word x.cells.size.toUInt64,word y.cells.size.toUInt64,a,b,i]
variable {x y : Key} {i n : Nat}

private theorem enter (c : Certificate q) :
    exec p policy (fuel+3) (frame q (args x y w)) [] m =
    run p policy q m fuel (if x.cells.size=y.cells.size then 3 else 12) (slots x y w none none none) := by
  let f := slots x y w none none none
  have e : IR.Cmp.eq.eval x.cells.size.toUInt64 y.cells.size.toUInt64=decide (x.cells.size=y.cells.size) := by
    apply Bool.eq_iff_iff.mpr
    simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' x.fits,UInt64.toNat_ofNat_of_lt' y.fits]
  have cmp : runOp policy f m (.cmp .eq (.reg 3) (.reg 4))=.ok ⟨decide (x.cells.size=y.cells.size),f,m⟩ := by
    rw [←e];rfl
  rw [frame,entry_vacant_locals c.vacant]
  calc
    _ = run p policy q m (fuel+2) 1 (f.set! 4 none) := step (ok:=true) (c.site 0) rfl
    _ = run p policy q m (fuel+1) 2 f := step (ok:=true) (c.site 1) rfl
    _ = _ := by simpa only [decide_eq_true_eq] using step (p:=p) (n:=fuel) (c.site 2) cmp

private theorem yes (c : Certificate q) :
    Returns p policy 2 ⟨q,10,slots x y w a b j⟩ m true (args x y 1) m :=
  ⟨slots x y 1 a b j,(step (ok:=true) (c.site 10) rfl).trans (ret (c.site 11)),rfl⟩
private theorem no (c : Certificate q) :
    Returns p policy 2 ⟨q,12,slots x y w a b j⟩ m true (args x y 0) m :=
  ⟨slots x y 0 a b j,(step (ok:=true) (c.site 12) rfl).trans (ret (c.site 13)),rfl⟩

private theorem walk (c : Certificate q) (same : x.cells.size=y.cells.size) (span : i+n=x.cells.size) :
    Returns p policy (6*n+3) ⟨q,4,slots x y w a b (word i.toUInt64)⟩ m true
      (args x y (if x.cells.toList.drop i=y.cells.toList.drop i then 1 else 0)) m := by
  induction n generalizing i a b with
  | zero =>
    have stop : i=x.cells.size := by omega
    let f := slots x y w a b (word i.toUInt64)
    have done : IR.Cmp.lt.eval i.toUInt64 x.cells.size.toUInt64=false := by simp [IR.Cmp.eval,stop]
    have test : runOp policy f m (.cmp .lt (.reg 7) (.reg 3))=.ok ⟨false,f,m⟩ := by rw [←done];rfl
    rw [List.drop_eq_nil_of_le (by simp [stop]),List.drop_eq_nil_of_le (by simp [stop,same]),if_pos rfl]
    exact (yes c).before (step (c.site 4) test)
  | succ n ih =>
    have lt : i<x.cells.size := by omega
    have ly : i<y.cells.size := by omega
    have fit := Nat.lt_trans lt x.fits
    let f := slots x y w a b (word i.toUInt64)
    let mid := slots x y w (word x.cells[i]) b (word i.toUInt64)
    let both := slots x y w (word x.cells[i]) (word y.cells[i]) (word i.toUInt64)
    have test : runOp policy f m (.cmp .lt (.reg 7) (.reg 3))=.ok ⟨true,f,m⟩ := by
      rw [←(cmp_lt fit x.fits).trans (decide_eq_true lt)];rfl
    have left : runOp policy f m (.load 5 0 (.reg 7))=.ok ⟨true,mid,m⟩ := by
      rw [loadCell (xs:=x.cells) rfl rfl fit,getElem?_pos x.cells i lt];rfl
    have right : runOp policy mid m (.load 6 1 (.reg 7))=.ok ⟨true,both,m⟩ := by
      rw [loadCell (xs:=y.cells) rfl rfl fit,getElem?_pos y.cells i ly];rfl
    have cmp : runOp policy both m (.cmp .eq (.reg 5) (.reg 6))=.ok ⟨x.cells[i]==y.cells[i],both,m⟩ := rfl
    have path (fuel) : run p policy q m (fuel+4) 4 f =
        run p policy q m fuel (if x.cells[i]=y.cells[i] then 8 else 12) both := calc
      _ = run p policy q m (fuel+3) 5 f := step (c.site 4) test
      _ = run p policy q m (fuel+2) 6 mid := step (c.site 5) left
      _ = run p policy q m (fuel+1) 7 both := step (c.site 6) right
      _ = _ := by simpa only [beq_iff_eq] using step (p:=p) (n:=fuel) (c.site 7) cmp
    rw [List.drop_eq_getElem_cons (show i<x.cells.toList.length by simpa),
        List.drop_eq_getElem_cons (show i<y.cells.toList.length by simpa)]
    simp only [Array.getElem_toList,List.cons.injEq]
    by_cases e : x.cells[i]=y.cells[i]
    · simp only [if_pos e] at path
      simp only [e,true_and]
      let next := slots x y w (word x.cells[i]) (word y.cells[i]) (word (i+1).toUInt64)
      have inc : runOp policy both m (.bin .add 7 (.reg 7) (.lit 1))=.ok ⟨true,next,m⟩ := by
        unfold next;rw [show (i+1).toUInt64=i.toUInt64+1 from UInt64.ofNat_add i 1];rfl
      have ran := ih (i:=i+1) (a:=word x.cells[i]) (b:=word y.cells[i]) (by omega)
      exact ran.before ((path _).trans ((step (c.site 8) inc).trans (jump (c.site 9))))
    · simp only [if_neg e] at path
      simp only [e,false_and,↓reduceIte]
      exact ((no c).before (path 2)).extend (by omega)

theorem Certificate.compares (c : Certificate q) (x y : Key) (w : UInt64) :
    Returns p policy (6*y.cells.size+7) (frame q (args x y w)) m true
      (args x y (if x.same y then 1 else 0)) m := by
  simp only [Key.same,decide_eq_true_eq]
  by_cases same : x.cells.size=y.cells.size
  · have run := walk (p:=p) (policy:=policy) (m:=m) (w:=w) (a:=none) (b:=none) c same
      (show 0+y.cells.size=x.cells.size by omega)
    have first := enter (p:=p) (policy:=policy) (m:=m) (x:=x) (y:=y) (w:=w) (fuel:=6*y.cells.size+4) c
    rw [if_pos same] at first
    exact run.before (first.trans (step (ok:=true) (c.site 3) rfl))
  · have diff : x.cells.toList≠y.cells.toList := by intro h;apply same;simpa using congrArg List.length h
    rw [if_neg diff]
    have first := enter (p:=p) (policy:=policy) (m:=m) (x:=x) (y:=y) (w:=w) (fuel:=2) c
    rw [if_neg same] at first
    exact ((no c).before first).extend (by omega)

end Equal
end Vive.Core.Reference.Library.OwnerKey
