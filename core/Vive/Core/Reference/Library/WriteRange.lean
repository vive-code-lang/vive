-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body

namespace Vive.Core.Reference.Library
open Machine

/-- Byte and element writes first check the same word interval. Their
    source views and the locals after slot 6 may differ. -/
structure WriteRange where
  cap : Nat
  items : Array Value
  first : UInt64
  source : Value
  width : Nat
  size : Nat
  read : readLength #[some source] 0 = .ok width
  extent : items.size = size
  sized : width < 2^64
  fit : size < 2^64

namespace WriteRange

@[inline] def code (no : Nat) (suffix : List Instr) : List Instr :=
  .step (.len 4 2) 1 1 :: .step (.bin .add 5 (.reg 1) (.reg 4)) 2 2 ::
  .step (.cmp .le (.reg 1) (.reg 5)) 3 no :: .step (.set 3 (.reg 5)) 4 4 ::
  .step (.len 6 0) 5 5 :: .step (.cmp .lt (.reg 6) (.reg 5)) 6 9 :: suffix

variable (r : WriteRange) (extra : Nat)

def stop := r.first.toNat+r.width
def args : Slots := #[some (.buffer r.cap r.items),word r.first,some r.source]
private def state (items : Array Value) (tail : List (Option Value)) (out n end_ len : Option Value) : Slots :=
  ⟨some (.buffer r.cap items)::word r.first::some r.source::out::n::end_::len::tail⟩

def bodySlots (items : Array Value) (tail : List (Option Value)) :=
  r.state items tail (word r.stop.toUInt64) (word r.width.toUInt64) (word r.stop.toUInt64) (word r.size.toUInt64)

private abbrev slots := r.state r.items (List.replicate extra none)
def measured := r.slots extra none (word r.width.toUInt64) (word r.stop.toUInt64) none
def work := r.bodySlots r.items (List.replicate extra none)

variable {more : List Instr} (h : Body q (code no more) (extra+4))
include h

theorem start :
    run p pol q m (fuel+3) 0 (entrySlots q r.args) =
      run p pol q m fuel (if r.stop<2^64 then 3 else no) (r.measured extra) := by
  let f := r.slots extra none none none none
  let s := r.slots extra none (word r.width.toUInt64) none none
  have read : readLength f 2 = .ok r.width := by
    simpa [readLength,liveAt,f,slots,state] using r.read
  have n : runOp pol f m (.len 4 2) = .ok ⟨true,s,m⟩ := by
    rw [runOp,read]
    simp [s,f,word,slots,state,Array.set!_eq_setIfInBounds] <;> rfl
  have add : runOp pol s m (.bin .add 5 (.reg 1) (.reg 4)) = .ok ⟨true,r.measured extra,m⟩ := by
    simp [runOp,readArg,liveAt,measured,slots,state,s,word,Array.set!_eq_setIfInBounds,stop] <;> rfl
  have test : runOp pol (r.measured extra) m (.cmp .le (.reg 1) (.reg 5)) =
      .ok ⟨decide (r.stop < 2^64),r.measured extra,m⟩ := by
    have ok := addition_fits r.first.toNat_lt r.sized
    simp [runOp,readArg,liveAt,measured,slots,state,word,stop,←ok] <;> rfl
  have initial : entrySlots q r.args = f := by
    rw [entry_vacant_locals h.vacant]
    simp [args,slots,state,f,List.replicate_succ]
  rw [initial,step (h.site 0) n,if_pos rfl,step (h.site 1) add,if_pos rfl,step (h.site 2) test]
  simp

theorem select (fit : r.stop < 2^64) :
    run p pol q m (fuel+3) 3 (r.measured extra) =
      run p pol q m fuel (if r.size < r.stop then 6 else 9) (r.work extra) := by
  let s := r.slots extra (word r.stop.toUInt64) (word r.width.toUInt64) (word r.stop.toUInt64) none
  have write : runOp pol (r.measured extra) m (.set 3 (.reg 5)) = .ok ⟨true,s,m⟩ := by
    simp [runOp,readArg,liveAt,measured,s,slots,state,word,Array.set!_eq_setIfInBounds] <;> rfl
  have old : runOp pol s m (.len 6 0) = .ok ⟨true,r.work extra,m⟩ := by
    simp [runOp,readLength,liveAt,s,work,bodySlots,slots,state,word,Array.set!_eq_setIfInBounds,←r.extent] <;> rfl
  have test : runOp pol (r.work extra) m (.cmp .lt (.reg 6) (.reg 5)) =
      .ok ⟨decide (r.size < r.stop),r.work extra,m⟩ := by
    rw [←cmp_lt r.fit fit]
    simp [runOp,readArg,liveAt,work,bodySlots,slots,state,word] <;> rfl
  rw [step (h.site 3) write,if_pos rfl,step (h.site 4) old,if_pos rfl,step (h.site 5) test]
  simp

/-- Overflow preserves the visible arguments. Both branches start with
    the original storage and the checked end. -/
theorem complete (exit_ : q.code[no]? = some (.ret false))
    (grow : r.stop < 2^64 → r.size < r.stop → Returns p pol n ⟨q,6,r.work extra⟩ m ok out final)
    (copy : r.stop ≤ r.size → Returns p pol k ⟨q,9,r.work extra⟩ m ok out final)
    (enough : max n k + 6 ≤ fuel)
    (overflow : ¬r.stop < 2^64 → ok = false ∧ out = r.args ∧ final = m) :
    Returns p pol fuel (frame q r.args) m ok out final := by
  by_cases fit : r.stop < 2^64
  · have before_ (steps : Nat) := r.start extra h (p := p) (pol := pol) (m := m) (fuel := steps+3)
    simp only [fit,↓reduceIte] at before_
    have enter (steps : Nat) := (before_ steps).trans (r.select extra h fit)
    by_cases big : r.size < r.stop
    · rw [if_pos big] at enter
      exact ((grow fit big).before (enter n)).extend (by omega)
    · rw [if_neg big] at enter
      exact ((copy (by omega)).before (enter k)).extend (by omega)
  · obtain ⟨rejected,restored,unchanged⟩ := overflow fit
    rw [rejected,restored,unchanged]
    have before_ := r.start extra h (p := p) (pol := pol) (m := m) (fuel := 1)
    rw [if_neg fit] at before_
    have tail : Returns p pol 1 ⟨q,no,r.measured extra⟩ m false r.args m :=
      ⟨_,ret exit_,rfl⟩
    exact (tail.before before_).extend (by omega)

end WriteRange
end Vive.Core.Reference.Library
