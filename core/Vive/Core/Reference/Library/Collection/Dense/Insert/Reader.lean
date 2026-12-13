-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Insert.Worker

/-! The boundary and capacity tests run before the first exchange. A
    refused insertion preserves the owner, the offer and memory. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Insert
open Machine

private theorem measured (h : Certificate q) (r : Request) :
    run p r.policy q r.mem (fuel+2) 0 (entrySlots q (slots r.cap r.items r.index r.item)) =
      run p r.policy q r.mem fuel 2 (state r.cap r.items r.index r.item) := by
  let f := #[some (.buffer r.cap r.items),word r.index,some r.item,none,none,none]
  let n := f.set! 3 (word r.items.size.toUInt64)
  have len : runOp r.policy f r.mem (.len 3 0)=.ok ⟨true,n,r.mem⟩ := rfl
  have cap : runOp r.policy n r.mem (.capacity 4 0)=.ok ⟨true,state r.cap r.items r.index r.item,r.mem⟩ := rfl
  rw [entry_vacant_locals h.vacant]
  exact (step (h.site 0) len).trans (step (h.site 1) cap)

theorem Certificate.executes (h : Certificate q) (r : Request) :
    (spec true r).runs p q (8+4*(spec true r).units) := by
  let f := state r.cap r.items r.index r.item
  have fit := Nat.lt_of_le_of_lt r.valid r.fit
  have check : runOp r.policy f r.mem (.cmp .le (.reg 1) (.reg 3)) =
      .ok ⟨decide (r.index.toNat≤r.items.size),f,r.mem⟩ := by
    rw [show decide (r.index.toNat≤r.items.size) = decide (r.index≤r.items.size.toUInt64) by
      simp [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' fit]];rfl
  have room : runOp r.policy f r.mem (.cmp .lt (.reg 3) (.reg 4)) =
      .ok ⟨decide (r.items.size<r.cap),f,r.mem⟩ := by
    rw [show decide (r.items.size<r.cap) = decide (r.items.size.toUInt64<r.cap.toUInt64) by
      simp [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_ofNat_of_lt' r.fit]];rfl
  have bad : Returns p r.policy 1 ⟨q,11,f⟩ r.mem false (slots r.cap r.items r.index r.item) r.mem :=
    ⟨f,ret (h.site 11),rfl⟩
  by_cases valid : r.index.toNat ≤ r.items.size
  · rw [decide_eq_true valid] at check
    by_cases spare : r.items.size < r.cap
    · simp only [spec,↓reduceIte,valid,spare,and_self,Adapter.Call.runs]
      rw [decide_eq_true spare] at room
      have set : runOp r.policy f r.mem (.set 5 (.reg 1)) =
          .ok ⟨true,carrying r.cap r.items r.index r.item r.index.toNat,r.mem⟩ := by
        simp only [carrying,UInt64.ofNat_toNat];rfl
      have body := h.loop (p:=p) (policy:=r.policy) (m:=r.mem) (i:=r.index) (x:=r.item)
        fit spare (Nat.add_sub_of_le valid)
      have run_ := (((body.before (step (h.site 4) set)).before (step (h.site 3) room)).before
        (step (h.site 2) check)).before (measured h r)
      exact run_.extend (by omega)
    · rw [decide_eq_false spare] at room
      simp only [spec,↓reduceIte,spare,and_false,Adapter.Call.runs]
      have run_ := ((bad.before (step (h.site 3) room)).before (step (h.site 2) check)).before (measured h r)
      exact run_.extend (by decide)
  · rw [decide_eq_false valid] at check
    simp only [spec,↓reduceIte,valid,false_and,Adapter.Call.runs]
    exact ((bad.before (step (h.site 2) check)).before (measured h r)).extend (by decide)

def insert? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (spec true) p q) := do
  let worker ← read? q
  return ⟨⟨8,4⟩,Certificate.executes worker.down⟩

def reserved? [DecidableEq Instr] (indexed : Bool) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (spec indexed) p q) :=
  match indexed with
  | true => insert? p q
  | false => push? p q

end Vive.Core.Reference.Library.Collection.Dense.Insert
