-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorSplice.Open.Code

/-! The donor takes displaced residents in the slots its leading
    replacement elements just vacated. Its surplus extends the vector. -/
namespace Vive.Core.Reference.Library.VectorSplice.Open
open Machine
variable (h : Certificate p q) (x : Input)

private theorem replaceAt (xs ys : List Value) (old item : Value) :
    IndexedBuffer.exchange (xs ++ old::ys).toArray xs.length item =
      some ((xs ++ item::ys).toArray,old) := by
  have hit : xs.length < (xs ++ old::ys).toArray.size := by simp
  simp only [IndexedBuffer.exchange,dif_pos hit]
  simp

private theorem test (x : Input) (fit : i < UInt64.size) :
    let s := scan x g i dst kept 0 rest
    runOp policy s m (.cmp .lt (.reg 9) (.reg 2)) = .ok ⟨decide (i<x.stop.toNat),s,m⟩ := by
  have lt := cmp_lt fit (UInt64.toNat_lt x.stop)
  rw [show x.stop.toNat.toUInt64=x.stop by simp] at lt
  rw [←lt]; rfl

include h in
private theorem swap (xs ys kept rest : List Value) (old item : Value) (below : xs.length<x.stop.toNat) :
    run p policy q m (n+6) 21 (scan x g xs.length (xs ++ old::ys) kept 0 (item::rest)) =
      run p policy q m n 21 (scan x g (xs.length+1) (xs ++ item::ys) (kept++[old]) 0 rest) := by
  let i := xs.length
  let a := scan x g i (xs ++ old::ys) kept 0 (item::rest)
  let b := scan x g i (xs ++ old::ys) kept 1 rest (some item)
  let c := scan x g i (xs ++ item::ys) kept 1 rest (some old)
  let d := scan x g i (xs ++ item::ys) (kept++[old]) 0 rest
  let e := scan x g (i+1) (xs ++ item::ys) (kept++[old]) 0 rest
  have fit := Nat.lt_trans below (UInt64.toNat_lt x.stop)
  have lt : runOp policy a m (.cmp .lt (.reg 9) (.reg 2)) = .ok ⟨true,a,m⟩ := by
    rw [←decide_eq_true below];exact test x fit
  have take : runOp policy a m (.compactNext 13 14) = .ok ⟨true,b,m⟩ := rfl
  have put : runOp policy b m (.exchange 0 (.reg 9) 14) = .ok ⟨true,c,m⟩ := by
    rw [exchange_buffer_at (cells:=(xs ++ old::ys).toArray) (cap:=x.allocation.cap)
      (i:=xs.length.toUInt64) (item:=item) rfl rfl rfl,UInt64.toNat_ofNat_of_lt' fit,replaceAt]
    rfl
  have keep : runOp policy c m (.compactKeep 13 14) = .ok ⟨true,d,m⟩ := by
    conv => rhs;unfold d scan;rw [show (kept++[old]).toArray=kept.toArray.push old by simp]
    rfl
  have advance : runOp policy d m (.bin .add 9 (.reg 9) (.lit 1)) = .ok ⟨true,e,m⟩ := by
    conv => rhs;unfold e scan;rw [show (i+1).toUInt64=i.toUInt64+1 by simp]
    rfl
  exact (step (h.body.site 21) lt).trans ((step (h.body.site 22) take).trans
    ((step (h.body.site 23) put).trans ((step (h.body.site 24) keep).trans
    ((step (h.body.site 25) advance).trans (jump (h.body.site 26))))))

include h in
theorem crossed (xs old ins ys kept rest : List Value) (len : ins.length=old.length)
    (last : xs.length+old.length=x.stop.toNat) :
    run p policy q m (n+6*old.length+1) 21 (scan x g xs.length (xs++old++ys) kept 0 (ins++rest)) =
      run p policy q m n 27 (scan x g x.stop.toNat (xs++ins++ys) (kept++old) 0 rest) := by
  induction old generalizing xs ins kept with
  | nil =>
    have empty : ins=[] := List.length_eq_zero_iff.mp len
    have end_ : xs.length=x.stop.toNat := last
    simp only [empty,end_,List.length_nil,List.append_nil,List.nil_append,Nat.mul_zero,Nat.add_zero]
    have cmp := test (g:=g) (policy:=policy) (m:=m) (dst:=xs++ys) (kept:=kept) (rest:=rest) x (UInt64.toNat_lt x.stop)
    rw [decide_eq_false (Nat.lt_irrefl _)] at cmp
    exact step (h.body.site 21) cmp
  | cons v vs ih =>
    cases ins with
    | nil => simp at len
    | cons w ws =>
      simp only [List.length_cons] at len last
      have cont := ih (xs++[w]) ws (kept++[v]) (by omega)
        (by simp only [List.length_append,List.length_singleton];omega)
      simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at cont
      have step_ := swap (g:=g) (policy:=policy) (m:=m) (n:=n+6*vs.length+1)
        h x xs (vs++ys) kept (ws++rest) v w (by omega)
      have fuel : n+6*(v::vs).length+1 = n+6*vs.length+1+6 := by simp;omega
      rw [fuel]
      simpa only [List.append_assoc,List.cons_append] using step_.trans cont

include h in
private theorem extend_ (dst kept rem : List Value) (space : dst.length<x.allocation.cap) :
    run p policy q m (n+2) 27 (scan x g i dst kept k (v::rem)) =
      run p policy q m n 27 (scan x g i (dst++[v]) kept (k+1) rem) := by
  let a := scan x g i dst kept k (v::rem)
  let b := scan x g i dst kept (k+1) rem (some v)
  let c := scan x g i (dst++[v]) kept (k+1) rem
  have take : runOp policy a m (.compactNext 13 14) = .ok ⟨true,b,m⟩ := rfl
  have put : runOp policy b m (.put 0 14) = .ok ⟨true,c,m⟩ := by
    rw [put_at (value:=v) (live:=dst.toArray) (cap:=x.allocation.cap) rfl rfl,if_pos (show dst.toArray.size<_ from space)]
    conv => rhs;unfold c scan;rw [show (dst++[v]).toArray=dst.toArray.push v by simp]
    rfl
  exact (step (h.body.site 27) take).trans (step (h.body.site 28) put)

include h in
theorem extras (dst kept rem : List Value) (space : dst.length+rem.length ≤ x.allocation.cap) :
    run p policy q m (n+2*rem.length+2) 27 (scan x g x.stop.toNat dst kept k rem) =
      run p policy q m n 30 (sealed x g (dst++rem) kept) := by
  induction rem generalizing dst k with
  | nil =>
    let a := scan x g x.stop.toNat dst kept k []
    let b := sealed x g dst kept
    have done : runOp policy a m (.compactNext 13 14) = .ok ⟨false,a,m⟩ := rfl
    let empty : Core.Compaction Value := ⟨kept.toArray,k,([]:List Value)⟩
    have read : readCompact a 13 = .ok (x.src.cap,empty) := rfl
    have held : empty.close = some kept.toArray := by
      simp [empty,Compaction.close,Compaction.finish,Compaction.contents]
    have close_ : runOp policy a m (.compactClose 3 13) = .ok ⟨true,b,m⟩ := by
      simp only [runOp,read,held,bind,Except.bind,pure,Except.pure]
      unfold a scan
      rw [show x.stop.toNat.toUInt64=x.stop by simp]
      rfl
    rw [List.append_nil]
    exact (step (h.body.site 27) done).trans (step (h.body.site 29) close_)
  | cons v vs ih =>
    simp only [List.length_cons] at space
    have tail_ := ih (k:=k+1) (dst++[v]) (by simp only [List.length_append,List.length_singleton];omega)
    rw [List.append_assoc,List.singleton_append] at tail_
    exact (extend_ (k:=k) (v:=v) h x dst kept vs (by omega)).trans tail_

def leading (x : Input) := x.leading ++ x.src.items.toList.take x.width
def base (x : Input) := leading x ++ x.trailing
def surplus (x : Input) := x.src.items.toList.drop x.width

theorem spans (x : Input) (ok : x.valid) (large : x.width ≤ x.src.len) :
    (leading x).length=x.stop.toNat ∧ (base x).length=x.dst.len ∧ (surplus x).length=x.surplus := by
  have ⟨left,_,right⟩ := x.lengths ok
  have head_ : (x.src.items.toList.take x.width).length = x.width :=
    (List.length_take ..).trans (Nat.min_eq_left large)
  have cut : (leading x).length=x.stop.toNat := by
    rw [leading,List.length_append,left,head_];exact Nat.add_sub_of_le ok.1
  exact ⟨cut,by rw [base,List.length_append,cut,right];exact Nat.add_sub_of_le ok.2,List.length_drop⟩

include h in
private theorem openDonor :
    run p policy q m (n+2) 19 (both x x.allocation.cap g) =
      run p policy q m n 21 (scan x g x.first.toNat x.dst.items.toList [] 0 x.src.items.toList) := by
  let a := both x x.allocation.cap g
  let b := a.set! 9 (word x.first)
  let c := scan x g x.first.toNat x.dst.items.toList [] 0 x.src.items.toList
  have begin_ : runOp policy a m (.set 9 (.reg 1)) = .ok ⟨true,b,m⟩ := rfl
  have take : runOp policy b m (.compactOpen 13 3 (.lit 0)) = .ok ⟨true,c,m⟩ := by
    rw [compactOpen_at policy b m 3 13 x.src.cap x.src.items (.lit 0) 0 rfl rfl,UInt64.toNat_zero,if_pos (Nat.zero_le _)]
    conv => rhs;unfold c scan;rw [show x.first.toNat.toUInt64=x.first by simp]
    rfl
  exact (step (h.body.site 19) begin_).trans (step (h.body.site 20) take)

include h in
theorem transferred (ok : x.valid) (large : x.width ≤ x.src.len) (got : x.allocation.ok) :
    run p policy q m (n+5+6*x.width+2*x.surplus) 19 (both x x.allocation.cap g) =
      run p policy q m n 30 (sealed x g (base x ++ surplus x) x.removed) := by
  let ins := x.src.items.toList.take x.width
  obtain ⟨cut,count,tail_⟩ := spans x ok large
  obtain ⟨pre,old,_⟩ := x.lengths ok
  have fit : ins.length=x.removed.length := by
    rw [old]
    exact (List.length_take ..).trans (Nat.min_eq_left large)
  have space : (base x).length+(surplus x).length ≤ x.allocation.cap := by
    rw [count,tail_];exact (x.capacity got).1
  have ends : x.leading.length+x.removed.length=x.stop.toNat := by
    rw [pre,old];exact Nat.add_sub_of_le ok.1
  have front_ := crossed (g:=g) (policy:=policy) (m:=m) (n:=n+2*(surplus x).length+2)
    h x x.leading x.removed ins x.trailing [] (surplus x) fit ends
  have full : x.leading++x.removed++x.trailing=x.dst.items.toList := Rearrange.divide _ ok.1
  have donor : ins++surplus x=x.src.items.toList := List.take_append_drop _ _
  rw [pre,full,donor,List.nil_append] at front_
  have tail := extras (k:=0) (n:=n) (g:=g) (policy:=policy) (m:=m) h x (base x) x.removed (surplus x) space
  have walk := (openDonor h x).trans (front_.trans tail)
  rw [old,tail_] at walk
  rw [show n+5+6*x.width+2*x.surplus=n+2*x.surplus+2+6*x.width+1+2 by omega]
  exact walk

end Vive.Core.Reference.Library.VectorSplice.Open
