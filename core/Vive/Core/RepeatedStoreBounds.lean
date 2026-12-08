import Vive.Core.Optimize.RepeatedStores
import Vive.Core.CopyBytes.Writes
import Vive.Core.Reference.Machine
import Vive.Core.WordUpdateBounds

namespace Vive.Core.RepeatedStores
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

/-- Byte mutation of one complete, representable field in its original region. -/
def writeField (view : ByteView) (m : Memory) (i : Nat) (word : UInt64) (layout : ByteLayout) : Memory :=
  let bytes := CopyBytes.writeBytes m.regions[view.region]! (view.start+i)
    (fun k => (word >>> (layout.shiftAt k).toUInt64).toUInt8) layout.bytes
  {m with regions := view.region.set m.regions bytes}

private theorem literal (s : Slots) (v : UInt64) : readArg s (.lit v) = .ok v := rfl

private theorem present (h : readArg s (.reg i) = .ok v) : i < s.size := by
  by_cases inside : i < s.size
  · exact inside
  · have miss := Array.getElem?_eq_none (xs := s) (Nat.le_of_not_lt inside)
    simp [readArg,liveAt,miss,bind,Except.bind] at h

/-- An immutable backing cannot receive even a single-byte store. -/
theorem refused_immutable (descriptor : readByteView s dst = .ok view)
    (index : readArg s cursor = .ok addr) (read : readArg s value = .ok word)
    (readonly : ¬ view.external) :
    runOp policy s m (.byteStore dst cursor value layout) = .ok ⟨false,s,m⟩ := by
  simp [runOp,descriptor,index,read,readonly,bind,Except.bind,pure,Except.pure]

/-- The reference store writes exactly the layout's bytes and leaves the slots unchanged. -/
theorem run_store_field (descriptor : readByteView s dst = .ok view)
    (index : readArg s cursor = .ok addr) (read : readArg s value = .ok word)
    (inside : addr.toNat + layout.bytes ≤ view.length) (valueFits : word ≤ layout.maxValue) (external : view.external) :
    runOp policy s m (.byteStore dst cursor value layout) =
      .ok ⟨true,s,writeField view m addr.toNat word layout⟩ := by
  have safe : ¬addr.toNat + layout.bytes > view.length := by omega
  have fitsValue := UInt64.not_lt.mpr valueFits
  simp only [runOp,external,Bool.not_true,Bool.or_false,descriptor,index,read,bind,Except.bind,decide_eq_false safe,decide_eq_false fitsValue,
    Bool.false_or,Bool.false_eq_true,if_false]
  cases layout <;> simp [writeField,CopyBytes.writeBytes,ByteLayout.bytes,Std.Range.forIn_eq_forIn_range',
    List.range',Id.run,bind,pure,Except.bind,Except.pure]

/-- Each iteration uses the same byte update and lane order as the original
    reference store. All slots, other regions and prior successful writes are
    carried through the actual reference operation. -/
theorem Loop.selected_store (loop : Loop p head) (view : ByteView) (beginning : first ≤ view.length)
    (fits : n ≤ (view.length-first) / loop.layout.bytes) (visit : j < n)
    (descriptor : readByteView s loop.view = .ok view)
    (index : readArg s (.reg loop.index) = .ok addr)
    (address : addr.toNat = first+j*loop.layout.bytes)
    (read : readArg s loop.value = .ok word) (valueFits : word ≤ loop.layout.maxValue) (external : view.external) :
    ∃ inc no, p.code[head]? = some (.step (.byteStore loop.view (.reg loop.index) loop.value loop.layout) inc no) ∧
      runOp policy s m (.byteStore loop.view (.reg loop.index) loop.value loop.layout) =
        .ok ⟨true,s,writeField view m addr.toNat word loop.layout⟩ := by
  obtain ⟨inc,_,_,no,store,_⟩ := loop.steps
  refine ⟨inc,no,store,?_⟩
  have total := room beginning fits
  have enough := Nat.mul_le_mul_right loop.layout.bytes (Nat.succ_le_of_lt visit)
  rw [Nat.succ_mul] at enough
  have safe : ¬ addr.toNat + loop.layout.bytes > view.length := by omega
  exact run_store_field descriptor index read (by omega) valueFits external

private theorem Updates.run (updates : Updates p first second latch index count stride)
    (different : index ≠ count) (cursor : readArg s (.reg index) = .ok pos)
    (counter : readArg s (.reg count) = .ok left) :
    let next := (s.set! index (some (.word (pos+stride)))).set! count (some (.word (left-1)))
    ∃ middle, Reference.Machine.advance program policy ⟨p,first,s⟩ stack m =
        .ok (.next ⟨p,second,middle⟩ stack m) ∧
      Reference.Machine.advance program policy ⟨p,second,middle⟩ stack m =
        .ok (.next ⟨p,latch,next⟩ stack m) := by
  dsimp only
  cases updates with
  | cursorFirst bump down =>
    have same : readArg (s.set! index (some (.word (pos+stride)))) (.reg count) = .ok left := by
      simpa [readArg,liveAt,Array.set!_eq_setIfInBounds,different] using counter
    exact ⟨_,bump.advanceWord cursor,by simpa [UInt64.sub_eq_add_neg] using down.advanceWord same⟩
  | countFirst down bump =>
    have same : readArg (s.set! count (some (.word (left-1)))) (.reg index) = .ok pos := by
      simpa [readArg,liveAt,Array.set!_eq_setIfInBounds,Ne.symm different] using cursor
    refine ⟨s.set! count (some (.word (left-1))),
      by simpa [UInt64.sub_eq_add_neg] using down.advanceWord counter,?_⟩
    have commute : (s.set! count (some (.word (left-1)))).set! index (some (.word (pos+stride))) =
        (s.set! index (some (.word (pos+stride)))).set! count (some (.word (left-1))) := by
      simp only [Array.set!_eq_setIfInBounds]
      exact Array.setIfInBounds_comm _ _ (Ne.symm different)
    rw [← commute]
    exact bump.advanceWord same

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

/-- Only the byte cursor and remaining count change during an admitted loop. -/
def Loop.exitSlots (loop : Loop proc head) (s : Slots) (index count : UInt64) :=
  (s.set! loop.index (some (.word index))).set! loop.count (some (.word count))

private theorem Loop.read_exit (loop : Loop proc head) (s : Slots) (i n : UInt64)
    (index : loop.index < s.size) (count : loop.count < s.size) :
    readArg (loop.exitSlots s i n) (.reg loop.index) = .ok i ∧
    readArg (loop.exitSlots s i n) (.reg loop.count) = .ok n := by
  have ne : loop.count ≠ loop.index := Ne.symm (by
    simpa using (List.nodup_cons.mp (List.nodup_cons.mp loop.distinct).2).1)
  simp [exitSlots,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,ne,
    index,count,bind,pure,Except.bind,Except.pure]

private theorem Loop.overwrite (loop : Loop proc head) (s : Slots) (i n j k : UInt64) :
    loop.exitSlots (loop.exitSlots s i n) j k = loop.exitSlots s j k := by
  apply Array.ext_getElem?
  intro q
  simp only [exitSlots,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,Array.size_setIfInBounds]
  split <;> simp_all

/-- The complete run stores consecutive fields in source order. -/
def fill (view : ByteView) (word : UInt64) (layout : ByteLayout) :
    Nat → Nat → Memory → Memory
  | 0, _, m => m
  | n+1, first, m => fill view word layout n (first+layout.bytes) (writeField view m first word layout)

open Reference.Machine

private theorem Loop.lap (loop : Loop proc head) (program : Checked) (stack : List Continuation)
    (s : Slots) (m : Memory) (view : ByteView) (first : Nat) (left value : UInt64)
    (index : readArg s (.reg loop.index) = .ok first.toUInt64)
    (counter : readArg s (.reg loop.count) = .ok left)
    (descriptor : readByteView s loop.view = .ok view) (read : readArg s loop.value = .ok value)
    (within : first+loop.layout.bytes ≤ view.length) (wordSize : view.length < UInt64.size)
    (fits : value ≤ loop.layout.maxValue) (external : view.external) :
    exec program policy (4+fuel) ⟨proc,head,s⟩ stack m =
      exec program policy fuel ⟨proc,if left-1 == 0 then loop.finish else head,
        loop.exitSlots s (first+loop.layout.bytes).toUInt64 (left-1)⟩ stack
        (writeField view m first value loop.layout) := by
  have w : 0 < loop.layout.bytes := by cases loop.layout <;> decide
  have encoded : first.toUInt64.toNat = first := by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega : first ≤ view.length) wordSize)]
  have one : 1 ≤ (view.length-first)/loop.layout.bytes := (Nat.le_div_iff_mul_le w).mpr (by omega)
  obtain ⟨_,_,_,write⟩ := loop.selected_store view (first := first) (n := 1) (j := 0)
    (by omega) one (by decide) descriptor index (by simpa using encoded) read fits external (policy := policy) (m := m)
  rw [encoded] at write
  obtain ⟨firstPC,secondPC,latch,_,store,updates,test⟩ := loop.steps
  let next := loop.exitSlots s (first.toUInt64 + loop.layout.bytes.toUInt64) (left-1)
  let mem := writeField view m first value loop.layout
  have ne : loop.index ≠ loop.count := by
    simpa using (List.nodup_cons.mp (List.nodup_cons.mp loop.distinct).2).1
  obtain ⟨middle,b,c⟩ := updates.run ne index counter (program := program) (policy := policy)
    (stack := stack) (m := mem)
  have last := (loop.read_exit s (first.toUInt64 + loop.layout.bytes.toUInt64) (left-1)
    (present index) (present counter)).2
  have zero : readArg next (.lit 0) = .ok 0 := rfl
  have dOk : runOp policy next mem (.cmp .eq (.reg loop.count) (.lit 0)) = .ok ⟨left-1 == 0,next,mem⟩ := by
    change readArg next (.reg loop.count) = .ok (left-1) at last
    simp [runOp,last,zero,IR.Cmp.eval,bind,pure,Except.bind,Except.pure]
  have a : advance program policy ⟨proc,head,s⟩ stack m = .ok (.next ⟨proc,firstPC,s⟩ stack mem) := by
    simp [advance,store,write,mem,bind,pure,Except.bind,Except.pure]
  change advance program policy ⟨proc,secondPC,middle⟩ stack mem = .ok (.next ⟨proc,latch,next⟩ stack mem) at c
  have d : advance program policy ⟨proc,latch,next⟩ stack mem =
      .ok (.next ⟨proc,if left-1 == 0 then loop.finish else head,next⟩ stack mem) := by
    simp [advance,test,dOk,bind,pure,Except.bind,Except.pure]
  rw [Nat.add_comm 4 fuel]
  simp only [exec,a,b,c,d,bind,Except.bind]
  simp [next,mem,UInt64.ofNat_add]

/-- Replacing a complete nonempty run leaves exactly the same continuation,
    live slots, memory and remaining instruction fuel at the source exit. -/
theorem Loop.exec_complete (loop : Loop proc head) (program : Checked) (stack : List Continuation)
    (s : Slots) (m : Memory) (view : ByteView) (n first : Nat) (value : UInt64)
    (nonempty : 0 < n) (inside : first+n*loop.layout.bytes ≤ view.length)
    (wordSize : view.length < UInt64.size)
    (index : readArg s (.reg loop.index) = .ok first.toUInt64)
    (counter : readArg s (.reg loop.count) = .ok n.toUInt64)
    (descriptor : readByteView s loop.view = .ok view) (read : readArg s loop.value = .ok value)
    (fits : value ≤ loop.layout.maxValue) (external : view.external) :
    exec program policy (4*n+fuel) ⟨proc,head,s⟩ stack m =
      exec program policy fuel ⟨proc,loop.finish,loop.exitSlots s (first+n*loop.layout.bytes).toUInt64 0⟩
        stack (fill view value loop.layout n first m) := by
  induction n generalizing first s m with
  | zero => omega
  | succ n ih =>
    have width : 0 < loop.layout.bytes := by cases loop.layout <;> decide
    rw [Nat.succ_mul] at inside
    have inFirst : first+loop.layout.bytes ≤ view.length := by omega
    have sub : (n+1).toUInt64 - 1 = n.toUInt64 := by
      change UInt64.ofNat (n+1) - 1 = n.toUInt64
      rw [UInt64.ofNat_add]
      simp
    have step := loop.lap program stack s m view first (n+1).toUInt64 value index counter descriptor
      read inFirst wordSize fits external (policy := policy) (fuel := 4*n+fuel)
    rw [sub] at step
    rw [show 4*(n+1)+fuel = 4+(4*n+fuel) by omega,step]
    cases n with
    | zero => simp [fill]
    | succ k =>
      have small : k+1 < UInt64.size := by
        have bound := Nat.le_mul_of_pos_right (k+1) width
        omega
      have nonzero : (k+1).toUInt64 ≠ 0 := by
        intro h
        have eq := congrArg UInt64.toNat h
        rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt small] at eq
        change k+1 = 0 at eq
        omega
      let first' := first+loop.layout.bytes
      let slots := loop.exitSlots s first'.toUInt64 (k+1).toUInt64
      let mem := writeField view m first value loop.layout
      have slotsRead := loop.read_exit s first'.toUInt64 (k+1).toUInt64 (present index) (present counter)
      have stable := loop.invariant_reads s first'.toUInt64 (k+1).toUInt64
      have rest := ih slots mem first' (by omega) (by dsimp [first']; omega) slotsRead.1 slotsRead.2
        (stable.1.trans descriptor) (stable.2.trans read)
      have endAddr : first'+(k+1)*loop.layout.bytes = first+(k+2)*loop.layout.bytes := by
        rw [Nat.succ_mul (k+1)]
        dsimp [first']; omega
      have test : ((k+1).toUInt64 == (0 : UInt64)) = false := beq_eq_false_iff_ne.mpr nonzero
      simp only [test,Bool.false_eq_true,if_false]
      rw [endAddr] at rest
      simpa only [slots,Loop.overwrite] using rest

end Vive.Core.RepeatedStores
