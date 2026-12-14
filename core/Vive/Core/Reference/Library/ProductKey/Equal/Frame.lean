-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Frames

namespace Vive.Core.Reference.Library.ProductKey.Equal
open Machine ContentKey
variable (a : Field X) (x y : X) (i n : Nat)

def left := (blank (2*n)).set! (2*i) (loan a x)
def both := (left a x i n).set! (2*i+1) (loan a y)

private theorem active (lt : i<n) :
    (both a x y i n)[2*i]?=some (loan a x) ∧ (both a x y i n)[2*i+1]?=some (loan a y) := by
  have l : 2*i<2*n := by omega
  have r : 2*i+1<2*n := by omega
  simp [both,left,blank,Array.set!_eq_setIfInBounds,l,r]

private theorem cleared :
    ((both a x y i n).set! (2*i) none).set! (2*i+1) none = blank (2*n) := by
  simp only [both,left,blank,Array.set!_eq_setIfInBounds]
  rw [Array.setIfInBounds_comm (loan a y) none (by omega)]
  simp [Array.setIfInBounds_setIfInBounds]

variable [ContentKey X] {fmt : Layout X}

theorem first (hit : fmt.fields[i]?=some a) :
    runOp pol (pair x y 1++blank (2*n)) m (.borrow (3+2*i) 0 ⟨true,[i]⟩)=
      .ok ⟨true,pair x y 1++left a x i n,m⟩ :=
  borrow (s:=pair x y 1) (j:=0) (k:=2*i) (x:=x) hit rfl

theorem second (hit : fmt.fields[i]?=some a) :
    runOp pol (pair x y 1++left a x i n) m (.borrow (3+(2*i+1)) 1 ⟨true,[i]⟩)=
      .ok ⟨true,pair x y 1++both a x y i n,m⟩ :=
  borrow (s:=pair x y 1) (j:=1) (k:=2*i+1) (x:=y) hit rfl

theorem feed (lt : i<n) :
    ([3+2*i,3+(2*i+1),2].map fun j => (pair x y 1++both a x y i n)[j]!).toArray =
      pair (a.project x) (a.project y) 1 := by
  let s := pair x y 1
  let t := both a x y i n
  obtain ⟨u,v⟩ := active a x y i n lt
  have left : (s++t)[3+2*i]! = loan a x := readExtra s t _ _ u
  have right : (s++t)[3+(2*i+1)]! = loan a y := readExtra s t _ _ v
  have val : (s++t)[2]! = word 1 := (visible s t).read 2 (by simp [s,pair])
  change #[(s++t)[3+2*i]!, (s++t)[3+(2*i+1)]!, (s++t)[2]!] = _
  rw [left,right,val];rfl

private theorem put3 (base : Slots) (r s t) (u v w : Option Value) :
    restoreArgs base [r,s,t] #[u,v,w] = ((base.set! r u).set! s v).set! t w := rfl

theorem restore (lt : i<n) (v : UInt64) :
    restoreArgs (pair x y 1++both a x y i n) [3+2*i,3+(2*i+1),2] (pair (a.project x) (a.project y) v)=
      pair x y v++both a x y i n := by
  let s := pair x y 1
  let t := both a x y i n
  have keep (k w) (hit : t[k]?=some w) : (s++t).set! (3+k) w=s++t := by
    rw [show 3=s.size from rfl,writeExtra,writeSame _ _ _ hit]
  obtain ⟨l,r⟩ := active a x y i n lt
  change restoreArgs (s++t) _ #[loan a x,loan a y,word v] = _
  rw [put3,keep _ _ l,keep _ _ r,writeFirst _ _ 2 (by simp [s,pair])]
  rfl

theorem release (v : UInt64) :
    runOp pol (pair x y v++both a x y i n) m (.endLoans [3+2*i,3+(2*i+1)]) =
      .ok ⟨true,pair x y v++blank (2*n),m⟩ := by
  let s := pair x y v
  let t := both a x y i n
  have h : ((s++t).set! (3+2*i) none).set! (3+(2*i+1)) none = s++blank (2*n) := by
    rw [show 3=s.size from rfl,writeExtra,writeExtra,cleared]
  simp only [runOp,List.foldl_cons,List.foldl_nil,pure,Except.pure]
  rw [h]

end Vive.Core.Reference.Library.ProductKey.Equal
