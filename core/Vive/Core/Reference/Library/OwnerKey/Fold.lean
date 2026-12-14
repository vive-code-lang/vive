-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body
import Vive.Core.Reference.Library.Digest

/-! An owner key is compared and hashed by its sequence of words.
    Its allocation identity belongs to the returned resident. -/
namespace Vive.Core.Reference.Library.OwnerKey
open Machine
open Digest (update)

structure Key where
  id : Nat
  cells : Array UInt64
  fits : cells.size < UInt64.size
  deriving DecidableEq

def Key.owner (x : Key) := Value.owner x.id x.cells
def Key.view (x : Key) := Value.reference x.owner
def Key.fold (x : Key) (state : UInt64) :=
  x.cells.toList.foldl update (update state x.cells.size.toUInt64)
def Key.hash (x : Key) := Vive.Collections.mixKey (x.fold Digest.seed)

theorem loadCell {xs : Array UInt64} (data : readWords f a=.ok xs.toSubarray) (pos : readArg f arg=.ok i.toUInt64)
    (small : i<UInt64.size) : runOp policy f m (.load j a arg)=
    .ok (match xs[i]? with | none => ⟨false,f,m⟩ | some v => ⟨true,f.set! j (word v),m⟩) := by
  have v : xs.toSubarray[i]?=xs[i]? := by
    simp [Array.toSubarray,Subarray.size,getElem?_def]
    split
    · rename_i h
      change some (xs[0+i]'(by omega)) = some xs[i];simp
    · rfl
  simp only [runOp,data,pos,UInt64.toNat_ofNat_of_lt' small,v,bind,Except.bind,pure,Except.pure]
  cases xs[i]? <;> rfl

namespace Fold

private def code : List Instr :=
  [.step (.len 2 0) 1 1,.step (.bin .xor 1 (.reg 1) (.reg 2)) 2 2,
   .step (.bin .mul 1 (.reg 1) (.lit 1099511628211)) 3 3,.step (.set 4 (.lit 0)) 4 4,
   .step (.load 3 0 (.reg 4)) 5 9,.step (.bin .xor 1 (.reg 1) (.reg 3)) 6 6,
   .step (.bin .mul 1 (.reg 1) (.lit 1099511628211)) 7 7,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 8 8,.jump 4,.ret true]
abbrev Certificate (q : CheckedProc) := Body q code 3
def certify? [DecidableEq Instr] (q : CheckedProc) := body? q code 3
def args (x : Key) (s : UInt64) := #[some x.view,word s]
private def slots (x : Key) (s : UInt64) (i : Nat) (item : Option Value) : Slots :=
  #[some x.view,word s,word x.cells.size.toUInt64,item,word i.toUInt64]

private theorem enter (c : Certificate q) (x : Key) (s : UInt64) :
    exec p policy (n+4) (frame q (args x s)) [] m =
    run p policy q m n 4 (slots x (update s x.cells.size.toUInt64) 0 none) := by
  let len := x.cells.size.toUInt64
  let f (h) := #[some x.view,word h,word len,none,none]
  rw [frame,entry_vacant_locals c.vacant]
  calc
    _ = run p policy q m (n+3) 1 (f s) := step (ok:=true) (c.site 0) rfl
    _ = run p policy q m (n+2) 2 (f (s ^^^ len)) := step (ok:=true) (c.site 1) rfl
    _ = run p policy q m (n+1) 3 (f (update s len)) := step (ok:=true) (c.site 2) rfl
    _ = _ := step (ok:=true) (c.site 3) rfl

private theorem walk (c : Certificate q) (x : Key) (s : UInt64) (i n : Nat) (span : i+n=x.cells.size) :
    Returns p policy (5*n+2) ⟨q,4,slots x s i item⟩ m true
      (args x ((x.cells.toList.drop i).foldl update s)) m := by
  induction n generalizing i s item with
  | zero =>
    have stop : i=x.cells.size := by omega
    have get : runOp policy (slots x s i item) m (.load 3 0 (.reg 4))=.ok ⟨false,slots x s i item,m⟩ := by
      rw [loadCell (xs:=x.cells) rfl rfl (stop.symm ▸ x.fits),Array.getElem?_eq_none (by omega)]
    rw [List.drop_eq_nil_of_le (by simp [stop])]
    exact ⟨_,(step (c.site 4) get).trans (ret (c.site 9)),rfl⟩
  | succ n ih =>
    have lt : i<x.cells.size := by omega
    let v := x.cells[i]
    let f (u) := slots x u i (word v)
    let next := slots x (update s v) (i+1) (word v)
    have get : runOp policy (slots x s i item) m (.load 3 0 (.reg 4))=.ok ⟨true,f s,m⟩ := by
      rw [loadCell (xs:=x.cells) rfl rfl (Nat.lt_trans lt x.fits),getElem?_pos x.cells i lt];rfl
    have inc : runOp policy (f (update s v)) m (.bin .add 4 (.reg 4) (.lit 1))=.ok ⟨true,next,m⟩ := by
      unfold next slots;rw [show (i+1).toUInt64=i.toUInt64+1 from UInt64.ofNat_add i 1];rfl
    let fuel := 5*n+2
    have path : run p policy q m (fuel+5) 4 (slots x s i item)=run p policy q m fuel 4 next := calc
      _ = run p policy q m (fuel+4) 5 (f s) := step (c.site 4) get
      _ = run p policy q m (fuel+3) 6 (f (s ^^^ v)) := step (ok:=true) (c.site 5) rfl
      _ = run p policy q m (fuel+2) 7 (f (update s v)) := step (ok:=true) (c.site 6) rfl
      _ = run p policy q m (fuel+1) 8 next := step (c.site 7) inc
      _ = _ := jump (c.site 8)
    rw [List.drop_eq_getElem_cons (show i<x.cells.toList.length by simpa),Array.getElem_toList,List.foldl_cons]
    exact (ih (update s v) (i+1) (by omega)).before path

theorem Certificate.folds (c : Certificate q) (x : Key) (s : UInt64) :
    Returns p policy (5*x.cells.size+6) (frame q (args x s)) m true (args x (x.fold s)) m := by
  exact (walk c x _ 0 x.cells.size (Nat.zero_add _)).before (enter c x s)

end Fold
end Vive.Core.Reference.Library.OwnerKey
