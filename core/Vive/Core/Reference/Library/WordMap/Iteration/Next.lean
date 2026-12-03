-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Iteration.Model
import Vive.Core.Reference.Library.WordMap.Storage
import Vive.Core.Reference.Library.WordMap.Home

/-! The selected consuming iterator yields the first remaining pair,
    skipping vacancies without invoking the allocator or any disposer. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Iteration

namespace Next
open Machine
variable {t : Table}

private def code : List Instr :=
  [.step (.unpack 0 [5,6]) 1 1,.step (.slen 7 5) 2 2,
   .step (.cmp .eq (.reg 7) (.lit 0)) 3 5,.step (.pack 0 [5,6]) 4 4,.ret false,
   .step (.set 8 (.reg 6)) 6 6,.step (.bin .add 6 (.reg 6) (.lit 1)) 7 7,
   .step (.stake 5 (.reg 8) 4) 8 5,.step (.unpack 4 [3,1,2]) 9 9,
   .step (.pack 0 [5,6]) 10 10,.ret true]

abbrev Kernel (q : CheckedProc) := Body q code 6
def kernel? [DecidableEq Instr] (q : CheckedProc) : Option (PLift (Kernel q)) := body? q code 6

private def slots (t : Table) (i : Nat) (last : Option Value) :=
  #[none,none,none,none,none,some t.storage,word i.toUInt64,word t.len.toUInt64,last]

private theorem enter (c : Kernel q) (v : Cursor.Ready cur) :
    exec p policy (fuel+3) (frame q (args .into cur)) [] m =
      run p policy q m fuel (if cur.len = 0 then 3 else 5) (slots cur.table cur.pos none) := by
  let tmp := slots cur.table cur.pos none
  let mid := tmp.set! 7 none
  have size : cur.len < 2^64 := Nat.lt_of_le_of_lt cur.table.len_le v.layout.fits
  have cond : IR.Cmp.eq.eval cur.len.toUInt64 0 = decide (cur.len = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' size]
  have cmp : runOp policy tmp m (.cmp .eq (.reg 7) (.lit 0)) = .ok ⟨decide (cur.len = 0),tmp,m⟩ := by
    rw [←cond]; rfl
  rw [frame,entry_vacant_locals c.vacant]
  calc
    _ = run p policy q m (fuel+2) 1 mid := step (ok := true) (c.site 0) rfl
    _ = run p policy q m (fuel+1) 2 tmp := step (ok := true) (c.site 1) rfl
    _ = _ := by simpa only [decide_eq_true_eq] using step (p := p) (n := fuel) (c.site 2) cmp

private theorem move (c : Kernel q) :
    run p policy q m (fuel+2) 5 (slots t i last) = run p policy q m fuel 7 (slots t (i+1) (word i.toUInt64)) := by
  let s := slots t i (word i.toUInt64)
  have inc : runOp policy s m (.bin .add 6 (.reg 6) (.lit 1)) = .ok ⟨true,slots t (i+1) (word i.toUInt64),m⟩ := by
    unfold slots
    rw [show (i+1).toUInt64 = i.toUInt64+1 by simp]; rfl
  calc
    _ = run p policy q m (fuel+1) 6 s := step (ok := true) (c.site 5) rfl
    _ = _ := step (c.site 6) inc

private theorem skip (c : Kernel q) (end_ : i+n = j) (lim : j < 2^64) (all : t.EmptyBefore j) :
    ∃ tmp, run p policy q m (fuel+3*n) 5 (slots t i last) = run p policy q m fuel 5 (slots t j tmp) := by
  induction n generalizing i last with
  | zero => have : i = j := by omega
            subst i; exact ⟨last,rfl⟩
  | succ n ih =>
    let tmp := word i.toUInt64
    let s := slots t (i+1) tmp
    have store : readIndexed s 5 = .ok (t.len,t.buckets) := rfl
    have ix : readArg s (.reg 8) = .ok i.toUInt64 := rfl
    have no : runOp policy s m (.stake 5 (.reg 8) 4) = .ok ⟨false,s,m⟩ := by
      simp only [runOp,store,ix,Table.buckets_at,all i (by omega),UInt64.toNat_ofNat_of_lt' (show i < 2^64 by omega),
        bind,Except.bind,pure,Except.pure]; rfl
    obtain ⟨endTemp,rest⟩ := ih (i := i+1) (last := tmp) (by omega)
    exact ⟨endTemp,(move c).trans ((step (c.site 7) no).trans rest)⟩

private theorem finish (c : Kernel q) (v : Cursor.Ready cur) (hit : cur.head = some x) :
    Returns p policy 6 ⟨q,5,slots cur.table cur.found last⟩ m true (output .into cur) m := by
  let t := cur.table
  let i := cur.found
  let next := Cursor.mk (t.put i none) (i+1)
  let slot := word i.toUInt64
  let len := word t.len.toUInt64
  let ready := slots t (i+1) slot
  let got := #[none,none,none,none,some x.record,some next.table.storage,word next.pos.toUInt64,len,slot]
  let unpacked := #[none,word x.key,word x.value,word (digest x.key),none,some next.table.storage,word next.pos.toUInt64,len,slot]
  let result := #[some (next.value .into),word x.key,word x.value,word (digest x.key),none,none,none,len,slot]
  have e := (v.hit hit).1
  have take : runOp policy ready m (.stake 5 (.reg 8) 4) = .ok ⟨true,got,m⟩ :=
    Table.take rfl rfl (Nat.lt_trans (Table.inside e) v.layout.fits) e
  have unpack : runOp policy got m (.unpack 4 [3,1,2]) = .ok ⟨true,unpacked,m⟩ := by
    simp [runOp,got,Pair.record,liveAt,unpacked,bind,Except.bind,pure,Except.pure,Array.set!_eq_setIfInBounds]
  refine ⟨result,?_,?_⟩
  · calc
      _ = run p policy q m 4 7 ready := move c
      _ = run p policy q m 3 8 got := step (c.site 7) take
      _ = run p policy q m 2 9 unpacked := step (c.site 8) unpack
      _ = run p policy q m 1 10 result := step (ok := true) (c.site 9) rfl
      _ = _ := ret (c.site 10)
  · rw [output,Cursor.rest,hit]; rfl

private theorem end_ (c : Kernel q) (v : Cursor.Ready cur) (empty : cur.head = none) :
    Returns p policy 5 (frame q (args .into cur)) m false (output .into cur) m := by
  let result := #[some (cur.value .into),none,none,none,none,none,none,word cur.len.toUInt64,none]
  refine ⟨result,?_,?_⟩
  · rw [enter c v,if_pos (cur.empty.mp empty)]
    calc
      _ = run p policy q m 1 4 result := step (ok := true) (c.site 3) rfl
      _ = _ := ret (c.site 4)
  · rw [output,Cursor.rest_none empty,empty]; rfl

def cost (cur : Cursor) := 3*cur.skip+9

theorem Kernel.yields (c : Kernel q) (v : Cursor.Ready cur) :
    Returns p policy (cost cur) (frame q (args .into cur)) m cur.head.isSome (output .into cur) m := by
  cases e : cur.head with
  | none => exact (end_ c v e).extend (by unfold cost; omega)
  | some x =>
    obtain ⟨cell,le,all⟩ := v.hit e
    have skip_ : cur.pos+cur.skip = cur.found := by simp [Cursor.skip,e]; omega
    have nonempty : cur.len ≠ 0 := by intro h; rw [cur.empty.mpr h] at e; contradiction
    obtain ⟨tmp,walk⟩ := skip (p := p) (policy := policy) (m := m) (fuel := 6) (last := none) c skip_
      (Nat.lt_trans (Table.inside cell) v.layout.fits) all
    have pre := enter (p := p) (policy := policy) (m := m) (fuel := 6+3*cur.skip) c v
    rw [if_neg nonempty] at pre
    rw [show cost cur = 6+3*cur.skip+3 by unfold cost; omega]
    exact (finish (last := tmp) c v e).before (pre.trans walk)

end Next

end Iteration

end Vive.Core.Reference.Library.WordMap
