-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Public.Workers

namespace Vive.Core.Reference.Library.Bytes.Walk.Public
open Adapter

private def limit : Mark → UInt64
  | .param f => f.limit
  | .scaled => 6300
  | .recovered => 6319

private theorem bounded (r : Request) (a : Mark) : (environment r).scalar a ≤ limit a := by
  have len := r.extent
  have code : ((errorCode r.reason).getD 0).toNat ≤ 19 := by cases r.reason <;> decide
  cases a
  case param f => exact f.bounded r
  case scaled =>
    have h : scaled r ≤ 6300 := by unfold scaled; omega
    apply UInt64.le_iff_toNat_le.mpr
    change (scaled r).toUInt64.toNat ≤ 6300
    rwa [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h (by decide))]
  case recovered =>
    have h : recovered r ≤ 6319 := by unfold recovered scaled; omega
    apply UInt64.le_iff_toNat_le.mpr
    change (recovered r).toUInt64.toNat ≤ 6319
    rwa [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h (by decide))]

private theorem recovery (x : Input k) : IR.Cmp.eq.eval x.val.flow.val.toUInt64 1 = k.enabled := by
  have small : x.val.flow.val < 64 := by have := x.val.flow.isLt; omega
  apply Bool.eq_iff_iff.mpr
  simp [IR.Cmp.eval,←UInt64.toNat_inj,Point.repr small,←enabled x]

private def compare? (k : Branch) (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (env k) op a b) :=
  match op,a,b with
  | .eq,.ref (.param .flow),.lit n =>
    if h : n = 1 then some ⟨k.enabled,fun x => by cases h; exact recovery x⟩ else none
  | .le,.ref a,.lit n =>
    if h : limit a ≤ n then some ⟨true,fun x => decide_eq_true (UInt64.le_trans (bounded x.val a) h)⟩ else none
  | _,_,_ => none

private def calculate? (k : Branch) (op : IR.Bin) (a b : Number Mark) : Option (Calculation (env k) op a b) :=
  match op,a,b with
  | .mul,.ref (.param .length),.lit n =>
    if h : n = 100 then some ⟨.ref .scaled,fun x => by
      change x.val.view.length.toUInt64 * n = (x.val.view.length*100).toUInt64
      simp [h]⟩ else none
  | .add,.ref .scaled,.lit n =>
    if h : errorCode k.reason = some n then some ⟨.ref .recovered,fun x => by
      change (scaled x.val).toUInt64 + n = (recovered x.val).toUInt64
      simp [recovered,reason x,h]⟩ else none
  | _,_,_ => none

private def paths (p : Checked) : Cases call Branch Mark Unit p where
  all := Branch.all
  covers := Branch.covers
  classify := branch
  world := env
  pattern := pattern
  meaning := meaning
  reader k := { worker := worker p k, compare := compare? k, calculate := calculate? k }

def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) := (paths p).certify? q

end Vive.Core.Reference.Library.Bytes.Walk.Public
