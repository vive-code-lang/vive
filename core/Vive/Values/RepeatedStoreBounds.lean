import Vive.Values.Optimize.RepeatedStores
import Vive.Values.CopyBytes

namespace Vive.Values.RepeatedStores
open Reference

private theorem room {first len n : Nat} {layout : ByteLayout} (beginning : first ≤ len)
    (fits : n ≤ (len-first) / layout.bytes) : first+n*layout.bytes ≤ len := by
  have width : 0 < layout.bytes := by cases layout <;> decide
  have prod := (Nat.le_div_iff_mul_le width).mp fits
  omega

/-- Every address used by a complete native run is representable, including
    the one-past-the-last index left in the original cursor. -/
theorem word_index (first len : UInt64) (layout : ByteLayout)
    (beginning : first.toNat ≤ len.toNat) (fits : n ≤ (len.toNat-first.toNat) / layout.bytes)
    (j : Nat) (visited : j ≤ n) :
    (first + j.toUInt64 * layout.bytes.toUInt64).toNat = first.toNat+j*layout.bytes := by
  have covered := room beginning fits
  have inside := Nat.mul_le_mul_right layout.bytes visited
  have limit := len.toNat_lt
  calc
    _ = (UInt64.ofNat first.toNat + j.toUInt64 * layout.bytes.toUInt64).toNat := by
      rw [UInt64.ofNat_toNat]
    _ = _ := by
      rw [← UInt64.ofNat_mul,← UInt64.ofNat_add,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]

/-- During a nonempty run the word countdown cannot wrap. Its first zero
    occurs exactly after the original number of successful stores. -/
theorem remaining (count : UInt64) (j : Nat) (within : j ≤ count.toNat) :
    (count-j.toUInt64).toNat = count.toNat-j ∧ (count-j.toUInt64 = 0 ↔ j = count.toNat) := by
  have small := Nat.lt_of_le_of_lt within count.toNat_lt
  have value : j.toUInt64.toNat = j := by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt small]
  have le : j.toUInt64 ≤ count := UInt64.le_iff_toNat_le.mpr (by rw [value]; exact within)
  have exactCount : (count-j.toUInt64).toNat = count.toNat-j := by
    rw [UInt64.toNat_sub_of_le count j.toUInt64 le,value]
  refine ⟨exactCount,?_⟩
  rw [← UInt64.toNat_inj,exactCount]
  change count.toNat-j = 0 ↔ j = count.toNat
  omega

private def field (view : ByteView) (m : Memory) (i : Nat) (word : UInt64) (layout : ByteLayout) : Memory :=
  let bytes := CopyBytes.writeBytes m.regions[view.region]! (view.start+i)
    (fun k => (word >>> (layout.shiftAt k).toUInt64).toUInt8) layout.bytes
  {m with regions := m.regions.set! view.region bytes}

private theorem literal (s : Slots) (v : UInt64) : readArg s (.lit v) = .ok v := rfl

/-- Each iteration uses the same byte update and lane order as the original
    reference store. All slots, other regions and prior successful writes are
    carried through the actual reference operation. -/
theorem Loop.selected_store (loop : Loop p head) (view : ByteView) (beginning : first ≤ view.length)
    (fits : n ≤ (view.length-first) / loop.layout.bytes) (visit : j < n)
    (descriptor : readByteView s loop.view = .ok view)
    (index : readArg s (.reg loop.index) = .ok addr)
    (address : addr.toNat = first+j*loop.layout.bytes)
    (read : readArg s loop.value = .ok word) (valueFits : word ≤ loop.layout.maxValue) :
    ∃ inc no, p.code[head]? = some (.step (.byteStore loop.view (.reg loop.index) loop.value loop.layout) inc no) ∧
      runOp policy s m (.byteStore loop.view (.reg loop.index) loop.value loop.layout) =
        .ok ⟨true,s,field view m addr.toNat word loop.layout⟩ := by
  obtain ⟨inc,_,_,no,_,_,store,_⟩ := loop.steps
  refine ⟨inc,no,store,?_⟩
  have total := room beginning fits
  have enough := Nat.mul_le_mul_right loop.layout.bytes (Nat.succ_le_of_lt visit)
  rw [Nat.succ_mul] at enough
  have safe : ¬ addr.toNat + loop.layout.bytes > view.length := by omega
  have fitsValue := UInt64.not_lt.mpr valueFits
  simp only [runOp,descriptor,index,read,bind,Except.bind,decide_eq_false safe,decide_eq_false fitsValue,
    Bool.false_or,Bool.false_eq_true,if_false]
  cases loop.layout <;> simp [field,CopyBytes.writeBytes,ByteLayout.bytes,Std.Range.forIn_eq_forIn_range',
    List.range',Id.run,bind,pure,Except.bind,Except.pure]

/-- The other three instructions advance precisely the cursor and count, then
    take the exit iff the new count is zero. They preserve the stored memory. -/
theorem Loop.counters (loop : Loop p head)
    (cursor : readArg s (.reg loop.index) = .ok pos)
    (counter : readArg s (.reg loop.count) = .ok left) :
    let advanced := s.set! loop.index (some (.word (pos+loop.layout.bytes.toUInt64)))
    let counted := advanced.set! loop.count (some (.word (left-1)))
    runOp policy s m (.bin .add loop.index (.reg loop.index) (.lit loop.layout.bytes.toUInt64)) =
        .ok ⟨true,advanced,m⟩ ∧
      runOp policy advanced m (.bin .sub loop.count (.reg loop.count) (.lit 1)) =
        .ok ⟨true,counted,m⟩ ∧
      runOp policy counted m (.cmp .eq (.reg loop.count) (.lit 0)) =
        .ok ⟨left-1 == 0,counted,m⟩ := by
  dsimp only
  have ne : loop.index ≠ loop.count := by
    have h := loop.distinct
    simpa using (List.nodup_cons.mp (List.nodup_cons.mp h).2).1
  have inside : loop.count < s.size := by
    by_cases h : loop.count < s.size
    · exact h
    · have absent := Array.getElem?_eq_none (xs := s) (Nat.ge_of_not_lt h)
      simp [readArg,liveAt,absent,bind,Except.bind] at counter
  let advanced := s.set! loop.index (some (.word (pos+loop.layout.bytes.toUInt64)))
  have same : readArg advanced (.reg loop.count) = .ok left := by
    simpa [advanced,readArg,liveAt,Array.set!_eq_setIfInBounds,ne] using counter
  have last : readArg (advanced.set! loop.count (some (.word (left-1)))) (.reg loop.count) = .ok (left-1) := by
    have size : loop.count < advanced.size := by simpa [advanced] using inside
    simp [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt size,
      bind,pure,Except.bind,Except.pure]
  exact ⟨by simp only [runOp,cursor,literal,Bin.eval,bind,pure,Except.bind,Except.pure],
    by change runOp _ advanced _ _ = _; simp only [runOp,same,literal,Bin.eval,bind,pure,Except.bind,Except.pure]; rfl,
    by change runOp _ (advanced.set! _ _) _ _ = _; simp only [runOp,last,literal,Cmp.eval,bind,pure,Except.bind,Except.pure]; rfl⟩

/-- Neither counter write can replace the descriptor or the value used by
    the next store, including a value held in a different mutable word slot. -/
theorem Loop.invariant_reads (loop : Loop p head) (s : Slots) (i n : UInt64) :
    let next := (s.set! loop.index (some (.word i))).set! loop.count (some (.word n))
    readByteView next loop.view = readByteView s loop.view ∧
      readArg next loop.value = readArg s loop.value := by
  dsimp only
  have untouched (j : Nat) (hi : loop.index ≠ j) (hn : loop.count ≠ j) :
      ((s.set! loop.index (some (.word i))).set! loop.count (some (.word n)))[j]? = s[j]? := by
    simp [Array.set!_eq_setIfInBounds,hi,hn]
  have different := (List.nodup_cons.mp loop.distinct).1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at different
  constructor
  · simp only [readByteView,liveAt,untouched loop.view (Ne.symm different.1) (Ne.symm different.2)]
  · cases h : loop.value with
    | lit => rfl
    | reg j =>
      have stable := loop.invariant
      rw [h] at stable
      have hi : loop.index ≠ j := fun eq => stable.1 (by rw [eq])
      have hn : loop.count ≠ j := fun eq => stable.2 (by rw [eq])
      simp only [readArg,liveAt,untouched j hi hn]

end Vive.Values.RepeatedStores
