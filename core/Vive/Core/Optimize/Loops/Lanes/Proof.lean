-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Body
import Vive.Core.Optimize.Loops.Proof
import Vive.Core.RepeatedStoreBounds
import Vive.Core.StoredWordBounds

namespace Vive.Core.Loops.Lanes

open Reference

/-- Values for one lane at group entry. Address arithmetic for a cursor is
    evaluated in mathematical integers before conversion to a Core word. -/
structure Inputs where
  slots : Slots
  mem : Memory
  cursors : Array Nat
  ordinal : Nat

def Inputs.word (input : Inputs) (slot : Nat) : Option UInt64 := do
  let word ← (readArg input.slots (.reg slot)).toOption
  if !input.cursors.contains slot then return word
  let index := word.toNat + input.ordinal
  guard (index < UInt64.size)
  return index.toUInt64

def Span.address? (span : Span) (input : Inputs) : Option (ByteView × UInt64) := do
  let view ← (readByteView input.slots span.view).toOption
  let index := (← input.word span.cursor).toNat + span.offset
  guard (index < UInt64.size && index < view.length)
  return (view, index.toUInt64)

def Value.eval? (input : Inputs) (terms : Array UInt64) : Value → Option UInt64
  | .literal word => some word
  | .input slot => input.word slot
  | .term index => terms[index]?

def Test.eval? (test : Test) (input : Inputs) (terms : Array UInt64) : Option Bool := do
  return test.cmp.eval (← test.left.eval? input terms) (← test.right.eval? input terms) == test.takeTrue

def Term.eval? (input : Inputs) (terms : Array UInt64) : Term → Option UInt64
  | .readByte span => do
    let (view, index) ← span.address? input
    return view.wordAt input.mem index.toNat .u8
  | .extent slot => do return (← (readByteView input.slots slot).toOption).length.toUInt64
  | .binary op x y => do return op.eval (← x.eval? input terms) (← y.eval? input terms)
  | .select test a b => do
    let v := if ← test.eval? input terms then a else b
    v.eval? input terms

/-- The same expression DAG and predicates carried by the selected plan.
    Preparation returns no publishable value at the first failed predicate. -/
def Body.values? (body : Body) (input : Inputs) : Option (Array UInt64) :=
  body.terms.foldlM (fun values term => (term.eval? input values).map values.push) #[]

def Body.prepare? (body : Body) (input : Inputs) : Option (Array UInt64) := do
  let values ← body.values? input
  for test in body.tests do guard (← test.eval? input values)
  return values

structure ByteWrite where
  slot : Nat
  index : UInt64
  value : UInt64

def Body.write? (body : Body) (input : Inputs) : Option ByteWrite := do
  let (span, value) ← body.store
  let (_, index) ← span.address? input
  let terms ← body.prepare? input
  return ⟨span.view, index, ← value.eval? input terms⟩

structure PreparedWrite where
  view : ByteView
  index : Nat
  value : UInt64

def ByteWrite.prepare (slots : Slots) (w : ByteWrite) : Option PreparedWrite :=
  match readByteView slots w.slot with
  | .error _ => none
  | .ok view =>
    if w.index.toNat + 1 ≤ view.length ∧ w.value ≤ ByteLayout.u8.maxValue then
      some ⟨view, w.index.toNat, w.value⟩
    else none

def PreparedWrite.apply (w : PreparedWrite) (m : Memory) : Memory :=
  RepeatedStores.writeField w.view m w.index w.value .u8

private theorem read_other [Inhabited α] (xs : Array α) (x : α) (apart : i ≠ j) :
    (xs.set! i x)[j]! = xs[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases inside : j < xs.size
  · have valid : j < (xs.setIfInBounds i x).size := by simpa using inside
    rw [getElem!_pos xs j inside, getElem!_pos (xs.setIfInBounds i x) j valid]
    exact Array.getElem_setIfInBounds_ne inside apart
  · have outside : ¬j < (xs.setIfInBounds i x).size := by simpa using inside
    rw [getElem!_neg xs j inside, getElem!_neg (xs.setIfInBounds i x) j outside]

private theorem read_written [Inhabited α] (xs : Array α) (x : α) (inside : i < xs.size) :
    (xs.set! i x)[i]! = x := by
  rw [Array.set!_eq_setIfInBounds]
  have valid : i < (xs.setIfInBounds i x).size := by simpa using inside
  rw [getElem!_pos (xs.setIfInBounds i x) i valid, Array.getElem_setIfInBounds_self valid]

private theorem other_byte (data : ByteArray) (value : UInt8) (apart : i ≠ j) :
    (data.set! i value)[j]! = data[j]! := by
  cases data with
  | mk bytes =>
    by_cases inside : j < bytes.size
    · have valid : j < (ByteArray.mk bytes).size := inside
      have updated : j < ((ByteArray.mk bytes).set! i value).size := by
        simpa [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds] using inside
      rw [getElem!_pos (ByteArray.mk bytes) j valid, getElem!_pos ((ByteArray.mk bytes).set! i value) j updated]
      exact Array.getElem_setIfInBounds_ne inside apart
    · have invalid : ¬ j < (ByteArray.mk bytes).size := inside
      have updated : ¬ j < ((ByteArray.mk bytes).set! i value).size := by
        simpa [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds] using inside
      rw [getElem!_neg (ByteArray.mk bytes) j invalid, getElem!_neg ((ByteArray.mk bytes).set! i value) j updated]

private theorem read_byte (v : ByteView) (m : Memory) (i : Nat) :
    v.wordAt m i .u8 = m.regions[v.region]![v.start+i]!.toUInt64 := by
  simp [ByteView.wordAt, ByteLayout.shiftAt, ByteLayout.bigEndian, ByteLayout.bytes,
    Std.Range.forIn_eq_forIn_range', List.range', Id.run, bind, pure]

/-- An earlier publication cannot change a later speculative read when their
    backing regions differ or their absolute byte addresses differ. This also
    covers disjoint windows into a single allocation. -/
theorem PreparedWrite.keeps_read (w : PreparedWrite) (view : ByteView) (index : Nat) (m : Memory)
    (present : view.region < m.regions.size)
    (apart : w.view.region ≠ view.region ∨ w.view.start + w.index ≠ view.start + index) :
    view.wordAt (w.apply m) index .u8 = view.wordAt m index .u8 := by
  rw [read_byte, read_byte]
  simp only [apply, RepeatedStores.writeField, ByteLayout.bytes, CopyBytes.writeBytes, Nat.add_zero]
  by_cases other : w.view.region ≠ view.region
  · rw [read_other _ _ other]
  · have same := Classical.not_not.mp other
    rw [same, read_written _ _ present]
    rcases apart with apart | apart
    · exact (other apart).elim
    · rw [other_byte _ _ apart]

/-- In a coincident in-place span, earlier lane publications occupy the same
    base plus smaller ordinals. They leave every later lane's input intact.
    The current lane must perform its own reads before publishing its store. -/
theorem PreparedWrite.coincident_prefix (writes : List PreparedWrite) (view : ByteView)
    (base next : Nat) (m : Memory) (present : view.region < m.regions.size)
    (earlier : ∀ w ∈ writes, w.view.region ≠ view.region ∨
      ∃ k < next, w.view.start + w.index = view.start + base + k) :
    view.wordAt (writes.foldl (fun mem w => w.apply mem) m) (base+next) .u8 =
      view.wordAt m (base+next) .u8 := by
  induction writes generalizing m with
  | nil => rfl
  | cons w rest ih =>
    have stillPresent : view.region < (w.apply m).regions.size := by
      simpa [apply,RepeatedStores.writeField,Array.set!_eq_setIfInBounds] using present
    have tail := ih (w.apply m) stillPresent (fun s mem => earlier s (.tail w mem))
    simp only [List.foldl_cons,tail]
    apply w.keeps_read view _ m present
    rcases earlier w (.head rest) with apart | ⟨k,prior,atByte⟩
    · exact .inl apart
    · right; omega

/-- A successful lane publishes exactly the bytes written by the original
    checked Core store. All slots and allocation/release receipts agree. -/
theorem ByteWrite.prepared_store (w : ByteWrite) (ready : w.prepare slots = some write) :
    runOp policy slots m (.byteStore w.slot (.lit w.index) (.lit w.value) .u8) =
      .ok ⟨true, slots, write.apply m⟩ := by
  cases descriptor : readByteView slots w.slot with
  | error msg => simp [prepare, descriptor] at ready
  | ok view =>
    by_cases fitted : w.index.toNat + 1 ≤ view.length ∧ w.value ≤ ByteLayout.u8.maxValue
    · simp only [prepare, descriptor, if_pos fitted, Option.some.injEq] at ready
      subst write
      exact RepeatedStores.run_store_field descriptor rfl rfl fitted.1 fitted.2
    · simp [prepare, descriptor, fitted] at ready

private def storeLap (policy : RunPolicy) (s : Result Effect) (w : ByteWrite) : Turn (Result Effect) :=
  match s with
  | .error _ => .leave s
  | .ok before =>
    let out := runOp policy before.slots before.mem (.byteStore w.slot (.lit w.index) (.lit w.value) .u8)
    match out with
    | .ok effect => if effect.ok then .again out else .leave out
    | .error _ => .leave out

private def publish (s : Result Effect) (w : PreparedWrite) : Result Effect :=
  s.map fun before => ⟨true, before.slots, w.apply before.mem⟩

/-- On a short view or overflowing byte, scalar replay returns the state
    produced by the original reference store after all preceding writes. -/
theorem ByteWrite.group_stores (policy : RunPolicy) (slots : Slots) (m : Memory)
    (writes : List ByteWrite) :
    Batch.validateOrReplay (prepare slots) publish (storeLap policy) writes (.ok ⟨true, slots, m⟩) =
      Batch.run (storeLap policy) writes (.ok ⟨true, slots, m⟩) := by
  let invariant := fun (s : Result Effect) => ∃ mem : Memory, s = .ok ⟨true, slots, mem⟩
  apply Batch.validateOrReplay_eq _ _ _ invariant
  · rintro state w ready ⟨mem, rfl⟩ prepared
    have same := w.prepared_store (policy := policy) (m := mem) prepared
    constructor
    · simp [storeLap, same, publish, Except.map]
    · exact ⟨_, rfl⟩
  · exact ⟨m, rfl⟩

/-- The low bits kept by a native unsigned lane of maximum value `cap`. -/
def narrow (cap : Nat) (word : UInt64) := (word.toNat % (cap+1)).toUInt64

private theorem narrow_fitted (fits : x.toNat ≤ cap) : narrow cap x = x := by
  simp [narrow, Nat.mod_eq_of_lt (by omega : x.toNat < cap+1)]

/-- With a bounded left operand, an oversized right operand always passes
    an unsigned order test and always fails equality. This is the guarded
    narrow comparison emitted for a wide captured word. -/
theorem narrow_left (cmp : IR.Cmp) (x y : UInt64) (cap : Nat) (fits : x.toNat ≤ cap) :
    cmp.eval x y =
      let inner := cmp.eval (narrow cap x) (narrow cap y)
      match cmp with
      | .eq => decide (y.toNat ≤ cap) && inner
      | .lt | .le => decide (cap < y.toNat) || inner := by
  by_cases room : y.toNat ≤ cap
  · cases cmp <;> simp [narrow_fitted fits, narrow_fitted room, room, Nat.not_lt_of_ge room]
  · have above : cap < y.toNat := by omega
    have lt : x < y := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have le : x ≤ y := UInt64.le_iff_toNat_le.mpr (by omega)
    have different : x ≠ y := by rintro rfl; omega
    cases cmp <;> simp [IR.Cmp.eval, room, above, lt, le, different]

/-- With a bounded right operand every unsigned equality or order test
    fails when the left operand exceeds the lane maximum. -/
theorem narrow_right (cmp : IR.Cmp) (x y : UInt64) (cap : Nat) (fits : y.toNat ≤ cap) :
    cmp.eval x y = (decide (x.toNat ≤ cap) && cmp.eval (narrow cap x) (narrow cap y)) := by
  by_cases room : x.toNat ≤ cap
  · simp [narrow_fitted fits, narrow_fitted room, room]
  · have lt : ¬ x < y := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    have le : ¬ x ≤ y := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    have different : x ≠ y := by rintro rfl; omega
    cases cmp <;> simp [IR.Cmp.eval, room, lt, le, different]

/-- Grouped modular accumulators begin at zero and join the live accumulator
    only on commit. Both supported operations preserve the original result,
    including unsigned addition across the word boundary. -/
theorem Combine.group_fold (op : Combine) (words : List UInt64) (initial : UInt64) :
    words.foldl op.binary.eval initial = op.binary.eval initial (words.foldl op.binary.eval 0) := by
  let combine := op.binary.eval
  letI : Std.Associative combine := ⟨by
    intro a b c
    cases op <;> simp [combine, Combine.binary, IR.Bin.eval, UInt64.add_assoc, UInt64.xor_assoc]⟩
  have zero : combine initial 0 = initial := by
    cases op <;> simp [combine, Combine.binary, IR.Bin.eval]
  change words.foldl combine initial = combine initial (words.foldl combine 0)
  conv => lhs; rw [← zero]
  exact List.foldl_assoc

/-- The number of contributions, rather than the caller's initial accumulator,
    controls the width of an additive batch. -/
theorem sum_bounded (words : List UInt64) (bounded : ∀ v ∈ words, v.toNat ≤ cap) :
    (words.map UInt64.toNat).sum ≤ words.length * cap := by
  induction words with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (bounded v (by simp))
      (ih fun w member => bounded w (by simp [member]))) (Nat.le_of_eq (Nat.add_comm ..))

private theorem narrow_sum (words : List UInt64) (initial : UInt32) :
    words.foldl (fun x y => x+y.toUInt32) initial = initial+UInt32.ofNat (words.map UInt64.toNat).sum := by
  induction words generalizing initial with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,UInt32.ofNat_add,← UInt32.add_assoc]
    rfl

private theorem wide_sum (words : List UInt64) (initial : UInt64) :
    words.foldl (· + ·) initial = initial+UInt64.ofNat (words.map UInt64.toNat).sum := by
  induction words generalizing initial with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,UInt64.ofNat_add,UInt64.ofNat_toNat,
      UInt64.add_assoc]

/-- Flushing a bounded 32-bit partial into any live 64-bit accumulator is
    exactly the original sequence of wrapping word additions. -/
theorem flush_sum32 (words : List UInt64) (initial : UInt64)
    (bounded : ∀ v ∈ words, v.toNat ≤ cap) (fits : words.length * cap < UInt32.size) :
    initial + (words.foldl (fun (x : UInt32) y => x+y.toUInt32) 0).toUInt64 =
      words.foldl (· + ·) initial := by
  let total := (words.map UInt64.toNat).sum
  have fit32 : total < UInt32.size := Nat.lt_of_le_of_lt (sum_bounded words bounded) fits
  have fit64 : total < UInt64.size := Nat.lt_trans fit32 (by decide)
  rw [narrow_sum,UInt32.zero_add,wide_sum]
  congr 1
  apply UInt64.toNat_inj.mp
  simp only [UInt32.toNat_toUInt64,UInt32.toNat_ofNat',UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt fit32).trans (Nat.mod_eq_of_lt fit64).symm

theorem flush_xor32 (words : List UInt64) (initial : UInt64)
    (bounded : ∀ v ∈ words, v.toNat < UInt32.size) :
    initial ^^^ (words.foldl (fun (x : UInt32) y => x ^^^ y.toUInt32) 0).toUInt64 =
      words.foldl (· ^^^ ·) initial := by
  have widen (xs : List UInt64) (start : UInt32) (fits : ∀ v ∈ xs, v.toNat < UInt32.size) :
      (xs.foldl (fun (x : UInt32) y => x ^^^ y.toUInt32) start).toUInt64 =
        xs.foldl (· ^^^ ·) start.toUInt64 := by
    induction xs generalizing start with
    | nil => rfl
    | cons w ws ih =>
      have same : w.toUInt32.toUInt64 = w := by
        apply UInt64.toNat_inj.mp
        simp [UInt32.toNat_toUInt64,UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (fits w (by simp))]
      simp only [List.foldl_cons,ih _ (fun v member => fits v (by simp [member])),
        UInt32.toUInt64_xor,same]
  rw [widen _ _ bounded]
  exact (Combine.group_fold .xor words initial).symm

end Vive.Core.Loops.Lanes
