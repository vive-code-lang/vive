import Vive.Values.Reference.Operations

namespace Vive.Values.ByteMoveMemory

/-- A block reads its entire source before changing its destination. -/
def block (m : Nat → UInt8) (s d n i : Nat) : UInt8 :=
  if d ≤ i ∧ i < d+n then m (s+(i-d)) else m i

/-- Appending a chunk on the right gives the original snapshot when moving
    left. The first write cannot touch the second chunk's source. -/
theorem forward_append (m : Nat → UInt8) (s d a b : Nat) (h : d ≤ s) :
    block (block m s d a) (s+a) (d+a) b = block m s d (a+b) := by
  funext i
  by_cases back : d+a ≤ i ∧ i < d+a+b
  · have whole : d ≤ i ∧ i < d+(a+b) := by omega
    have fresh : ¬ (d ≤ s+a+(i-(d+a)) ∧ s+a+(i-(d+a)) < d+a) := by omega
    simp only [block, if_pos back, if_neg fresh, if_pos whole]
    congr 1
    omega
  · by_cases front : d ≤ i ∧ i < d+a
    · have whole : d ≤ i ∧ i < d+(a+b) := by omega
      simp only [block, if_neg back, if_pos front, if_pos whole]
    · have whole : ¬ (d ≤ i ∧ i < d+(a+b)) := by omega
      simp only [block, if_neg back, if_neg front, if_neg whole]

/-- Prepending a chunk on the left gives the original snapshot when moving
    right. The first write cannot touch the remaining left source. -/
theorem backward_prepend (m : Nat → UInt8) (s d a b : Nat) (h : s ≤ d) :
    block (block m (s+a) (d+a) b) s d a = block m s d (a+b) := by
  funext i
  by_cases front : d ≤ i ∧ i < d+a
  · have whole : d ≤ i ∧ i < d+(a+b) := by omega
    have fresh : ¬ (d+a ≤ s+(i-d) ∧ s+(i-d) < d+a+b) := by omega
    simp only [block, if_pos front, if_neg fresh, if_pos whole]
  · by_cases back : d+a ≤ i ∧ i < d+a+b
    · have whole : d ≤ i ∧ i < d+(a+b) := by omega
      simp only [block, if_neg front, if_pos back, if_pos whole]
      congr 1
      omega
    · have whole : ¬ (d ≤ i ∧ i < d+(a+b)) := by omega
      simp only [block, if_neg front, if_neg back, if_neg whole]

/-- The subtraction used for preflight makes even an end-point update that
    reaches the last representable length exact. -/
theorem checked_end (s n len : UInt64) (start : s ≤ len) (count : n ≤ len-s) :
    s.toNat+n.toNat ≤ len.toNat ∧ (s+n).toNat = s.toNat+n.toNat := by
  have atMost := UInt64.le_iff_toNat_le.mp count
  rw [UInt64.toNat_sub_of_le len s start] at atMost
  have within := UInt64.le_iff_toNat_le.mp start
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := len.toNat_lt; omega)]
  omega

/-- Scalar execution in address order, with a single read-before-write step. -/
def scanUp (m : Nat → UInt8) (s d : Nat) : Nat → Nat → UInt8
  | 0 => m
  | k+1 => block (scanUp m s d k) (s+k) (d+k) 1

/-- Scalar execution in descending address order, with the high suffix first. -/
def scanDown (m : Nat → UInt8) (s d : Nat) : Nat → Nat → UInt8
  | 0 => m
  | k+1 => block (scanDown m (s+1) (d+1) k) s d 1

private theorem empty (m : Nat → UInt8) (s d : Nat) : block m s d 0 = m := by
  funext i
  have h : ¬ (d ≤ i ∧ i < d+0) := by omega
  exact if_neg h

theorem up_snapshot (m : Nat → UInt8) (s d : Nat) (order : d ≤ s) (n : Nat) :
    scanUp m s d n = block m s d n := by
  induction n with
  | zero => exact (empty m s d).symm
  | succ n ih => rw [scanUp,ih,forward_append m s d n 1 order]

theorem down_snapshot (m : Nat → UInt8) (s d : Nat) (order : s ≤ d) (n : Nat) :
    scanDown m s d n = block m s d n := by
  induction n generalizing s d with
  | zero => exact (empty m s d).symm
  | succ n ih =>
    rw [scanDown,ih (s+1) (d+1) (by omega),backward_prepend m s d 1 n order]
    rw [Nat.add_comm 1 n]

/-- The final load is observable even if a later instruction uses it. Native
    execution can read it before the bulk operation. -/
theorem last_up (m : Nat → UInt8) (s d k : Nat) (order : d ≤ s) :
    scanUp m s d k (s+k) = m (s+k) := by
  rw [up_snapshot m s d order]
  exact if_neg (by omega)

theorem last_down (m : Nat → UInt8) (s d k : Nat) (order : s ≤ d) :
    scanDown m (s+1) (d+1) k s = m s := by
  rw [down_snapshot m (s+1) (d+1) (by omega)]
  exact if_neg (by omega)

/-- The two endpoint guards in each emitted direction imply all accesses fit
    in that single view. All intermediate index updates are exact. -/
theorem forward_guard (s d n len : UInt64) (order : d ≤ s) (start : s ≤ len)
    (room : n ≤ len-s) :
    s.toNat+n.toNat ≤ len.toNat ∧ d.toNat+n.toNat ≤ len.toNat ∧
    (s+n).toNat = s.toNat+n.toNat ∧ (d+n).toNat = d.toNat+n.toNat := by
  obtain ⟨endS,exactS⟩ := checked_end s n len start room
  have before := UInt64.le_iff_toNat_le.mp order
  have cap := len.toNat_lt
  refine ⟨endS,by omega,exactS,?_⟩
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]

theorem backward_guard (s d n len : UInt64) (order : s ≤ d) (limit : d ≤ len)
    (room : n ≤ s) :
    n.toNat ≤ s.toNat ∧ n.toNat ≤ d.toNat ∧ s.toNat ≤ len.toNat ∧
    (s-n).toNat = s.toNat-n.toNat ∧ (d-n).toNat = d.toNat-n.toNat := by
  have before := UInt64.le_iff_toNat_le.mp order
  have cap := UInt64.le_iff_toNat_le.mp limit
  have fits := UInt64.le_iff_toNat_le.mp room
  exact ⟨fits,by omega,by omega,UInt64.toNat_sub_of_le s n room,
    UInt64.toNat_sub_of_le d n (UInt64.le_iff_toNat_le.mpr (by omega))⟩

open Reference

private theorem octet_bytes : ByteLayout.u8.bytes = 1 := rfl
private theorem octet_shift (i : Nat) : ByteLayout.u8.shiftAt i = 8 * i := rfl

theorem read_octet (v : ByteView) (m : Memory) (i : Nat) :
    v.wordAt m i .u8 = (m.regions[v.region]![v.start+i]!).toUInt64 := by
  simp [ByteView.wordAt,octet_bytes,octet_shift,
    Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure]

theorem load_octet (v : ByteView) (get : readByteView slots view = .ok v)
    (index : readArg slots src = .ok s) (fits : s.toNat < v.length) :
    runOp policy slots m (.byteLoad reg view src .u8) =
      .ok ⟨true,slots.set! reg (.some (.word (m.regions[v.region]![v.start+s.toNat]!).toUInt64)),m⟩ := by
  have room : ¬ (v.length < s.toNat+1) := by omega
  simp [runOp,get,index,octet_bytes,room,bind,Except.bind,pure,Except.pure,read_octet]

private theorem read_set (data : ByteArray) (d i : Nat) (value : UInt8) (hi : i < data.size) :
    (data.set! d value)[i]! = if i = d then value else data[i]! := by
  cases data with
  | mk arr =>
    rw [getElem!_pos _ _ (by simpa [ByteArray.set!,ByteArray.size,Array.set!_eq_setIfInBounds] using hi)]
    by_cases same : i = d
    · rw [if_pos same]
      subst d
      change (arr.setIfInBounds i value)[i]'_ = value
      apply Array.getElem_setIfInBounds_self
    · rw [if_neg same,getElem!_pos (ByteArray.mk arr) i hi]
      change (arr.setIfInBounds d value)[i]'_ = arr[i]'hi
      exact Array.getElem_setIfInBounds_ne hi (Ne.symm same)

/-- On every backed address, the Reference byte-array update implements the
    single-byte step used in the two scan inductions. -/
theorem store_one (data : ByteArray) (s d i : Nat) (hi : i < data.size) :
    (data.set! d data[s]!)[i]! = block (fun j => data[j]!) s d 1 i := by
  rw [read_set data d i _ hi]
  by_cases same : i = d
  · subst i
    simp [block]
  · have outside : ¬ (d ≤ i ∧ i < d+1) := by omega
    simp only [if_neg same,block,if_neg outside]

/-- The store in a recognized pair writes exactly the octet previously loaded
    by the real evaluator, even if both offsets refer to the same region. -/
theorem store_octet (v : ByteView) (get : readByteView slots view = .ok v)
    (index : readArg slots dst = .ok d) (value : readArg slots arg = .ok (v.wordAt m s .u8))
    (fits : d.toNat < v.length) :
    let data := m.regions[v.region]!
    let changed := data.set! (v.start+d.toNat) data[v.start+s]!
    runOp policy slots m (.byteStore view dst arg .u8) =
      .ok ⟨true,slots,{m with regions := m.regions.set! v.region changed}⟩ := by
  have room : ¬ (v.length < d.toNat+1) := by omega
  have bound : ¬ v.wordAt m s .u8 > ByteLayout.u8.maxValue := by
    rw [read_octet, UInt64.not_lt, UInt64.le_iff_toNat_le]
    exact Nat.le_of_lt_succ (UInt8.toNat_lt _)
  simp only [runOp,get,index,value,octet_bytes,bind,Except.bind,decide_eq_false room,
    decide_eq_false bound,Bool.false_or,Bool.false_eq_true,if_false,Std.Range.forIn_eq_forIn_range']
  simp [octet_shift,octet_bytes,List.range',pure,Except.pure,
    bind,Except.bind,read_octet]

end Vive.Values.ByteMoveMemory
