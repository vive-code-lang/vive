-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.ArithmeticProofs
import Vive.Core.Optimize.Loops.Lanes.Body
import Vive.Core.Optimize.Loops.Lanes.BitTransfer
import Vive.Core.Optimize.Loops.Proof
import Vive.Core.RepeatedStoreBounds
import Vive.Core.Reference.FrameOccupancy.Projections
import Vive.IEEE.TruncationBounds

namespace Vive.Core.Loops.Lanes

open Reference

/-- Values for one lane at group entry. Address arithmetic for a cursor is
    evaluated in mathematical integers before conversion to a Core word. -/
structure Inputs where
  slots : Slots
  mem : Memory
  cursors : Array Nat
  ordinal : Nat
  images : String → Array UInt64 := fun _ => #[]

def Inputs.word (input : Inputs) (slot : Nat) : Option UInt64 := do
  let actual ← (liveAt input.slots slot).toOption
  let word ← match actual with
    | .word w => some w
    | .octet b => some b.toUInt64
    | .fp _ raw => some raw.toNat.toUInt64
    | _ => none
  if !input.cursors.contains slot then return word
  let index := word.toNat + input.ordinal
  guard (index < UInt64.size)
  return index.toUInt64

def cellBits? : Reference.Value → Option UInt64
  | .word n => some n
  | .octet n => some n.toUInt64
  | _ => none

def Inputs.image? (input : Inputs) (source : ImageSource) (i : Nat) : Option UInt64 := do
  match source with
  | .worker name => (input.images name)[i]?
  | .cells slot =>
    let store ← (liveAt input.slots slot).toOption
    cellBits? (← FrameOccupancy.Composition.resident store i)

def Inputs.extent (input : Inputs) (slot : Nat) : Option UInt64 := do
  return (← (readByteView input.slots slot).toOption).length.toUInt64

def Inputs.origin? (input : Inputs) (origin : Origin) : Option UInt64 :=
  origin.resolve (fun t => Capture.read? t input.word) input.extent fun i width => do
    let x ← input.word i
    if x.toNat * width.toNat < UInt64.size then some (x * width) else none

def Span.address? (span : Span) (input : Inputs) : Option (ByteView × UInt64) := do
  let view ← (readByteView input.slots span.view).toOption
  let origin ← span.base.elim (some 0) input.origin?
  let index := span.indexAt origin.toNat (← input.word span.cursor).toNat
  guard (index < UInt64.size && index + span.layout.bytes ≤ view.length)
  return (view, index.toUInt64)

def Value.eval? (input : Inputs) (terms : Array UInt64) : Value → Option UInt64
  | .literal word => some word
  | .input slot => input.word slot
  | .term index => terms[index]?

def Test.eval? (test : Test) (input : Inputs) (terms : Array UInt64) : Option Bool := do
  return test.cmp.eval (← test.left.eval? input terms) (← test.right.eval? input terms) == test.takeTrue

private def raw (p : IEEE.Precision) (word : UInt64) := BitVec.ofNat p.width word.toNat

/-- Evaluate the checked scalar vocabulary on its ABI bit representation.
    The frame checker establishes operand kinds. The builder handles checked
    narrow conversions before inserting a scalar node. -/
private def scalarBits : ScalarOp UInt64 UInt64 → Option UInt64
  | .integer op a b => op.eval a b
  | .copy x | .wordOfBool x | .wordOfOctet x | .bits _ x => some x
  | .boolSet b => some (if b then 1 else 0)
  | .boolXor x y => some (if x != y then 1 else 0)
  | .octetOfWord x => if x ≤ 255 then some x else none
  | .fromBits p x => if x.toNat < 2^p.width then some x else none
  | .project .. | .tag .. => none
  | .ofWord p x => some (IEEE.ofWord p x).toNat.toUInt64
  | .convert p q x => some (IEEE.convert p q (raw p x)).toNat.toUInt64
  | .neg p x => some (IEEE.negate p (raw p x)).toNat.toUInt64
  | .sqrt p x => some (IEEE.sqrt p (raw p x)).toNat.toUInt64
  | .binary p op x y => some (op.apply p (raw p x) (raw p y)).toNat.toUInt64
  | .fma p x y z => some (IEEE.fma p (raw p x) (raw p y) (raw p z)).toNat.toUInt64

def gatherAddress? (input : Inputs) (terms : Array UInt64) (slot : Nat)
    (layout : ByteLayout) (index : Value) : Option (ByteView × UInt64) := do
  let view ← (readByteView input.slots slot).toOption
  let offset ← index.eval? input terms
  guard (offset.toNat + layout.bytes ≤ view.length)
  return (view, offset)

def Term.eval? (input : Inputs) (terms : Array UInt64) : Term → Option UInt64
  | .imageRead source count dst index => do
    let ordinal ← index.eval? input terms
    let row ← input.image? source ordinal.toNat
    if ordinal.toNat < count ∧ row.toNat ≤ dst.upper.toNat then some row else none
  | .gather slot layout index => do
    let (view, offset) ← gatherAddress? input terms slot layout index
    return view.wordAt input.mem offset.toNat layout
  | .read span => do
    let (view, index) ← span.address? input
    return view.wordAt input.mem index.toNat span.layout
  | .scalar op => do
    scalarBits (← op.traverse (Value.eval? input terms) (Value.eval? input terms))
  | .fromInt32 p signed x => do
    return (← IEEE.fromInt32? p signed (← x.eval? input terms)).toNat.toUInt64
  | .trunc p k x => do IEEE.Ambient.truncate? p k (raw p (← x.eval? input terms))
  | .extent slot => input.extent slot
  | .zeros side x => do return side.count (← x.eval? input terms)
  | .magnitude x => do return wordMagnitude (← x.eval? input terms)
  | .binary op x y => do return op.eval (← x.eval? input terms) (← y.eval? input terms)
  | .select test a b => do
    let v := if ← test.eval? input terms then a else b
    v.eval? input terms

/-- An inactive arm satisfies the bound without reading its operand. -/
theorem conditional_bound (branch : Test) (x : Value) (cap : UInt64)
    (got : branch.eval? input terms = some active) :
    ((Term.select branch x (.literal cap)).eval? input terms).map
      (fun w => IR.Cmp.le.eval w cap) =
    if active then (x.eval? input terms).map (fun w => IR.Cmp.le.eval w cap)
    else some true := by
  cases active <;> simp [Term.eval?, got, Value.eval?, IR.Cmp.eval]

/-- The guarded native cast can use any carrier with enough magnitude
    bits. In particular, both word destinations may use a signed cast. -/
theorem trunc_below_limit (p : IEEE.Precision) (x : Value) (k : Nat) (hk : k ≤ 63)
    (got : x.eval? input terms = some w) (small : (raw p w).toNat < p.integerLimit k) :
    ∃ m e, IEEE.decode p (raw p w) = .finite false m e ∧
      let q := IEEE.Ambient.whole m e
      q < 2^k ∧ ∀ kind : IEEE.Ambient.IntKind, k ≤ kind.power →
        (Term.trunc p kind x).eval? input terms = some q.toUInt64 := by
  simpa [Term.eval?,got] using IEEE.Ambient.truncate_nonnegative p (raw p w) k hk small

theorem trunc_signed (p : IEEE.Precision) (x : Value) (kind : IEEE.Ambient.IntKind)
    (hs : kind.signed) (got : x.eval? input terms = some w)
    (valid : (raw p w).toNat % 2^(p.width-1) < p.integerLimit kind.power ∨
      (raw p w).toNat = 2^(p.width-1) + p.integerLimit kind.power) :
    ∃ z, IEEE.Ambient.integral (IEEE.decode p (raw p w)) = some z ∧ kind.contains z ∧
      (Term.trunc p kind x).eval? input terms = some (IEEE.Ambient.wire z) := by
  simpa [Term.eval?,got] using IEEE.Ambient.truncate_signed p (raw p w) kind hs valid

private theorem raw32_fits (bits : BitVec 32) : bits.toNat.toUInt64.toNat ≤ 0xffffffff := by
  have small := bits.isLt
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  omega

theorem Term.fromInt32_bound
    (got : (Term.fromInt32 .binary32 signed x).eval? input values = some w) :
    w.toNat ≤ 0xffffffff := by
  simp only [Term.eval?,bind,Option.bind_eq_some] at got
  obtain ⟨_,_,bits,_,eq⟩ := got
  cases eq
  exact raw32_fits bits

theorem Term.fromInt32_unsigned_bound
    (got : (Term.fromInt32 p false x).eval? input values = some w) :
    w.toNat ≤ p.integerLimit 32 := by
  simp only [Term.eval?,bind,Option.bind_eq_some] at got
  obtain ⟨v,_,bits,cast,eq⟩ := got
  cases eq
  rw [UInt64.toNat_ofNat']
  exact Nat.le_trans (Nat.mod_le ..) (IEEE.fromInt32_upper _ _ cast)

theorem Term.trunc_result (got : (Term.trunc p kind x).eval? input values = some w) :
    ∃ z, kind.contains z ∧ w.toBitVec = BitVec.ofInt 64 z := by
  simp only [Term.eval?,IEEE.Ambient.truncate?,bind,Option.bind_eq_some] at got
  obtain ⟨_,_,z,_,cast⟩ := got
  split at cast
  · rename_i fits
    cases cast
    exact ⟨z,fits,rfl⟩
  · contradiction

private theorem scalarBits_bound (op : ScalarOp UInt64 UInt64) (got : scalarBits op = some w) :
    w.toNat ≤ scalarCap op := by
  have full : w.toNat ≤ StoredWord.wordMax := Nat.le_of_lt_succ w.toNat_lt
  cases op with
  | ofWord p x =>
    simp only [scalarBits,Option.some.injEq] at got
    subst w
    rw [UInt64.toNat_ofNat']
    exact Nat.le_trans (Nat.mod_le ..) (IEEE.ofWord_upper _ _ (Nat.le_refl 64) x.toNat_lt)
  | convert _ p _ | neg p _ | sqrt p _ | binary p _ _ _ | fma p _ _ _ =>
    cases p <;> first | exact full | (simp only [scalarBits,Option.some.injEq] at got; subst w; exact raw32_fits _)
  | _ => exact full

private theorem scalarCap_traverse (op : ScalarOp Value Value) (f : Value → Option UInt64)
    (got : op.traverse f f = some mapped) : scalarCap mapped = scalarCap op := by
  cases op <;> simp [ScalarOp.traverse,Option.bind_eq_some] at got
  all_goals repeat' rcases got with ⟨_,_,got⟩
  all_goals first | rfl | (cases ‹IEEE.Precision› <;> first | rfl | (cases ‹IEEE.Precision› <;> rfl))

theorem Term.scalar_bound (op : ScalarOp Value Value)
    (observed : (Term.scalar op).eval? input values = some w) : w.toNat ≤ scalarCap op := by
  simp only [Term.eval?] at observed
  cases got : op.traverse (Value.eval? input values) (Value.eval? input values) with
  | none => simp [got] at observed
  | some mapped =>
    rw [← scalarCap_traverse op _ got]
    exact scalarBits_bound mapped (by simpa [got] using observed)

def WordNonfinite (p : IEEE.Precision) (word : UInt64) := IEEE.Nonfinite p (raw p word)

theorem Term.truncationInput_finite (t : Term)
    (source : t.truncationInput? p = some i) (eval : t.eval? input prior = some out) :
    ∃ w, prior[i]? = some w ∧ ¬WordNonfinite p w := by
  unfold Term.truncationInput? at source
  split at source <;> try contradiction
  all_goals
    simp at source
    obtain ⟨prec,idx⟩ := source
    rw [← prec,idx] at eval
    cases h : prior[i]? with
    | none => simp [Term.eval?,Value.eval?,h] at eval
    | some w =>
      refine ⟨w,rfl,?_⟩
      cases dec : IEEE.decode p (raw p w) <;>
        simp [Term.eval?,Value.eval?,h,IEEE.Ambient.truncate?,IEEE.Ambient.integral,WordNonfinite,
          IEEE.Nonfinite,IEEE.Number.isFinite,dec] at eval ⊢

private theorem nonfinite_encoded {v : IEEE.Raw p} (bad : IEEE.Nonfinite p v) :
    WordNonfinite p v.toNat.toUInt64 := by
  have small : v.toNat < UInt64.size := by cases p <;> have h := v.isLt <;> exact Nat.lt_of_lt_of_le h (by decide)
  simpa only [WordNonfinite,raw,UInt64.toNat_ofNat',Nat.mod_eq_of_lt small,BitVec.ofNat_toNat,BitVec.setWidth_eq] using bad

/-- A nonfinite operand reaching this node cannot disappear in a finite
    result. Checked bit casts and integer operations break the chain. -/
theorem Term.nonfinite_of_input (op : ScalarOp Value Value)
    (parents : nonfiniteInputs? p op = some inputs) (member : v ∈ inputs)
    (bad : ∀ value, v.eval? input values = some value → WordNonfinite p value)
    (observed : (Term.scalar op).eval? input values = some w) : WordNonfinite p w := by
  cases op <;> try simp [nonfiniteInputs?] at parents
  case sqrt q x =>
    by_cases eq : q = p
    · subst q; simp [nonfiniteInputs?] at parents; subst inputs; simp at member; subst v
      cases ha : x.eval? input values <;> simp [Term.eval?,ScalarOp.traverse,ha,scalarBits] at observed
      rename_i a; subst w
      exact nonfinite_encoded (IEEE.sqrt_nonfinite (bad a ha))
    · simp [nonfiniteInputs?,eq] at parents
  case binary q op x y =>
    by_cases eq : q = p
    · subst q
      cases ha : x.eval? input values <;> cases hb : y.eval? input values <;>
        simp [Term.eval?,ScalarOp.traverse,ha,hb,scalarBits] at observed
      rename_i a b; subst w
      apply nonfinite_encoded
      cases op <;> simp [nonfiniteInputs?] at parents <;> subst inputs <;> simp at member
      · rcases member with rfl | rfl
        · exact IEEE.add_nonfinite (.inl (bad a ha))
        · exact IEEE.add_nonfinite (.inr (bad b hb))
      · subst v; exact IEEE.add_nonfinite (.inl (bad a ha))
      · rcases member with rfl | rfl
        · exact IEEE.mul_nonfinite (.inl (bad a ha))
        · exact IEEE.mul_nonfinite (.inr (bad b hb))
      · subst v; exact IEEE.div_nonfinite_left (bad a ha)
    · simp [nonfiniteInputs?,eq] at parents
  case fma q x y z =>
    by_cases eq : q = p
    · subst q; simp [nonfiniteInputs?] at parents; subst inputs; simp at member
      cases ha : x.eval? input values <;> cases hb : y.eval? input values <;> cases hc : z.eval? input values <;>
        simp [Term.eval?,ScalarOp.traverse,ha,hb,hc,scalarBits] at observed
      rename_i a b c; subst w
      apply nonfinite_encoded
      rcases member with rfl | rfl | rfl
      · exact IEEE.fma_nonfinite (.inl (bad a ha))
      · exact IEEE.fma_nonfinite (.inr (.inl (bad b hb)))
      · exact IEEE.fma_nonfinite (.inr (.inr (bad c hc)))
    · simp [nonfiniteInputs?,eq] at parents

/-- The same expression DAG and predicates carried by the selected plan.
    Preparation returns no publishable value at the first failed predicate. -/
def Body.values? (body : Body) (input : Inputs) : Option (Array UInt64) :=
  body.terms.foldlM (fun values term => (term.eval? input values).map values.push) #[]

def Body.prepare? (body : Body) (input : Inputs) : Option (Array UInt64) :=
  (body.values? input).filter fun values =>
    body.windows.all (fun last => (last.address? input).isSome) &&
    body.tests.allM (·.eval? input values) == some true

structure ByteWrite where
  slot : Nat
  index : UInt64
  value : UInt64
  layout : ByteLayout := .u8

structure PreparedWrite where
  view : ByteView
  index : Nat
  value : UInt64
  layout : ByteLayout := .u8

def ByteWrite.prepare (slots : Slots) (w : ByteWrite) : Option PreparedWrite :=
  match readByteView slots w.slot with
  | .error _ => none
  | .ok view =>
    if w.index.toNat + w.layout.bytes ≤ view.length ∧ w.value ≤ w.layout.maxValue ∧ view.external then
      some ⟨view, w.index.toNat, w.value, w.layout⟩
    else none

def Body.prepareWrites? (body : Body) (input : Inputs) : Option (List PreparedWrite) := do
  let terms ← body.prepare? input
  body.fields.toList.mapM fun (span,value) => do
    let (_, index) ← span.address? input
    let write : ByteWrite := ⟨span.view,index,← value.eval? input terms,span.layout⟩
    write.prepare input.slots

def PreparedWrite.apply (w : PreparedWrite) (m : Memory) : Memory :=
  RepeatedStores.writeField w.view m w.index w.value w.layout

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

private theorem outside_field (data : ByteArray) (first : Nat) (byte : Nat → UInt8) (width atByte : Nat)
    (apart : atByte < first ∨ first + width ≤ atByte) :
    (CopyBytes.writeBytes data first byte width)[atByte]! = data[atByte]! := by
  induction width with
  | zero => rfl
  | succ n ih =>
    rw [CopyBytes.writeBytes, other_byte _ _ (by omega : first+n ≠ atByte)]
    exact ih (by omega)

/-- A complete field leaves every byte outside its physical interval intact,
    including another window into the same backing allocation. -/
theorem PreparedWrite.keeps_read (w : PreparedWrite) (view : ByteView) (index : Nat) (m : Memory)
    (present : view.region.valid m.regions)
    (apart : w.view.region ≠ view.region ∨ view.start + index < w.view.start + w.index ∨
      w.view.start + w.index + w.layout.bytes ≤ view.start + index) :
    view.wordAt (w.apply m) index .u8 = view.wordAt m index .u8 := by
  rw [read_byte, read_byte]
  simp only [apply, RepeatedStores.writeField]
  by_cases other : w.view.region ≠ view.region
  · rw [ByteRegion.set_other other.symm]
  rw [Classical.not_not.mp other]
  by_cases external : view.region.stored?.isSome
  · rw [ByteRegion.set_self present external, outside_field _ _ _ _ _ (apart.resolve_left other)]
  rw [ByteRegion.set_readonly external]

/-- Source-order publication of disjoint earlier fields leaves the next
    input byte intact, including reads through a coincident backing view. -/
theorem PreparedWrite.coincident_prefix (writes : List PreparedWrite) (view : ByteView)
    (base next : Nat) (m : Memory) (present : view.region.valid m.regions)
    (earlier : ∀ w ∈ writes, w.view.region ≠ view.region ∨
      w.view.start + w.index + w.layout.bytes ≤ view.start + (base + next)) :
    view.wordAt (writes.foldl (fun mem w => w.apply mem) m) (base+next) .u8 =
      view.wordAt m (base+next) .u8 := by
  induction writes generalizing m with
  | nil => rfl
  | cons w rest ih =>
    have stillPresent : view.region.valid (w.apply m).regions := by
      simpa [apply,RepeatedStores.writeField,Array.set!_eq_setIfInBounds] using present
    have tail := ih (w.apply m) stillPresent (fun s mem => earlier s (.tail w mem))
    simp only [List.foldl_cons,tail]
    exact w.keeps_read view _ m present ((earlier w (.head rest)).imp_right Or.inr)

/-- A successful lane publishes exactly the bytes written by the original
    checked Core store. All slots and allocation/release receipts agree. -/
theorem ByteWrite.prepared_store (w : ByteWrite) (ready : w.prepare slots = some write) :
    runOp policy slots m (.byteStore w.slot (.lit w.index) (.lit w.value) w.layout) =
      .ok ⟨true, slots, write.apply m⟩ := by
  cases descriptor : readByteView slots w.slot with
  | error msg => simp [prepare, descriptor] at ready
  | ok view =>
    by_cases fitted : w.index.toNat + w.layout.bytes ≤ view.length ∧ w.value ≤ w.layout.maxValue ∧ view.external
    · simp only [prepare, descriptor, if_pos fitted, Option.some.injEq] at ready
      subst write
      exact RepeatedStores.run_store_field descriptor rfl rfl fitted.1 fitted.2.1 fitted.2.2
    · simp [prepare, descriptor, fitted] at ready

private def storeLap (policy : RunPolicy) (s : Result Effect) (w : ByteWrite) : Turn (Result Effect) :=
  match s with
  | .error _ => .leave s
  | .ok before =>
    let out := runOp policy before.slots before.mem (.byteStore w.slot (.lit w.index) (.lit w.value) w.layout)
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

@[simp] theorem Combine.least_nat (a b : UInt64) :
    (Combine.least.eval a b).toNat = min a.toNat b.toNat := by
  simp only [Combine.eval,Combine.apply,UInt64.lt_iff_toNat_lt]
  split <;> omega

/-- Discarding low bits and shifting back is a mask at the original width. -/
theorem clearLowBits (x count : UInt64) :
    (x >>> count) <<< count = x &&& ((~~~0) <<< count) := by
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp [UInt64.toBitVec_shiftLeft,UInt64.toBitVec_shiftRight,BitVec.getElem_shiftLeft']
  by_cases before : i < count.toNat % 64
  · simp [before]
  have index : count.toNat % 64 + (i - count.toNat % 64) = i := by omega
  simp [before,index,hi]
  intro _
  exact BitVec.getElem_allOnes _ (by omega)

private theorem clippedLowDistance (x y : UInt64) (width threshold : Nat)
    (narrow : width ≤ 64) (input : x.toNat < 2^width) (space : y.toNat + threshold ≤ 2^width) :
    min ((x-y).toNat &&& (2^width-1)) threshold = min (x-y).toNat threshold := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : y.toNat ≤ x.toNat
  · have small : (x-y).toNat < 2^width := by
      rw [UInt64.toNat_sub_of_le x y (UInt64.le_iff_toNat_le.mpr h)]
      exact Nat.lt_of_le_of_lt (Nat.sub_le ..) input
    rw [Nat.mod_eq_of_lt small]
  have fits : 2^width ≤ 2^64 := Nat.pow_le_pow_right (by decide) narrow
  have under : (x-y).toNat = 2^64 - y.toNat + x.toNat := by
    rw [UInt64.toNat_sub, Nat.mod_eq_of_lt]
    omega
  have low : 2^width - y.toNat + x.toNat < 2^width := by omega
  have align : (2^64-2^width) % 2^width = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.pow_dvd_pow 2 narrow) (Nat.dvd_refl _))
  have trim : (x-y).toNat % 2^width = 2^width - y.toNat + x.toNat := by
    have split : (x-y).toNat = (2^64-2^width) + (2^width-y.toNat+x.toNat) := by omega
    rw [split, Nat.add_mod, align, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt low]
  rw [trim, under, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

/-- Clamping the shifted unsigned distance is equivalent to clamping
    its low lane at the scaled threshold before the shift. -/
private theorem cappedDistance (x y : UInt64) (width amount limit : Nat)
    (narrow : width ≤ 64) (input : x.toNat < 2^width)
    (space : y.toNat + (limit <<< amount) ≤ 2^width) :
    min ((x-y).toNat >>> amount) limit =
      min ((x-y).toNat &&& (2^width-1)) (limit <<< amount) >>> amount := by
  rw [clippedLowDistance x y width _ narrow input space]
  simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  have step := Nat.two_pow_pos amount
  by_cases h : (x-y).toNat < limit * 2^amount
  · rw [Nat.min_eq_left (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul step).mpr h)), Nat.min_eq_left (Nat.le_of_lt h)]
  · have cap := Nat.le_of_not_gt h
    rw [Nat.min_eq_right ((Nat.le_div_iff_mul_le step).mpr cap), Nat.min_eq_right cap, Nat.mul_div_cancel _ step]

/-- The word operations in the lane lowerer retain the original minimum.
    `amount` is the effective shift count, after the Core modulo. -/
theorem cappedDistanceWord (x y stop : UInt64) (width amount : Nat)
    (small : width < 64) (count : amount < 64) (input : x.toNat < 2^width)
    (space : y.toNat + (stop.toNat <<< amount) ≤ 2^width) :
    Combine.least.eval ((x-y) >>> amount.toUInt64) stop =
      (Combine.least.eval ((x-y) &&& (2^width-1).toUInt64) (stop.toNat <<< amount).toUInt64) >>> amount.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have sizes : 2^width < 2^64 := Nat.pow_lt_pow_of_lt (by decide) small
  have countFits : amount < 2^64 := by omega
  have maskFits : 2^width-1 < 2^64 := by omega
  have stopFits : (stop.toNat <<< amount) < 2^64 := by omega
  simpa only [Combine.least_nat, UInt64.toNat_shiftRight, UInt64.toNat_and, Nat.toUInt64, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt countFits, Nat.mod_eq_of_lt count, Nat.mod_eq_of_lt maskFits, Nat.mod_eq_of_lt stopFits]
    using cappedDistance x y width amount stop.toNat (Nat.le_of_lt small) input space

@[simp] theorem Combine.greatest_nat (a b : UInt64) :
    (Combine.greatest.eval a b).toNat = max a.toNat b.toNat := by
  simp only [Combine.eval,Combine.apply,UInt64.lt_iff_toNat_lt]
  split <;> omega

private theorem select_extremum (test : Test) (yes no : Value) (reverse : Bool)
    (fits : (if reverse then test.isMinimum no yes else test.isMinimum yes no) = true) :
    (Term.select test yes no).eval? input values = (do
      let a ← yes.eval? input values
      let b ← no.eval? input values
      return (if reverse then Combine.greatest else Combine.least).eval a b) := by
  rcases test with ⟨cmp,x,y,taken⟩
  cases reverse <;> cases cmp <;> cases taken <;> simp [Test.isMinimum] at fits
  all_goals
    rcases fits with ⟨rfl,rfl⟩
    cases hx : yes.eval? input values <;> cases hy : no.eval? input values <;>
      simp [Term.eval?,Test.eval?,IR.Cmp.eval,hx,hy,Combine.eval,Combine.apply,
        UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]
  all_goals
    split <;> (try split) <;> simp [hx,hy] <;> apply UInt64.toNat_inj.mp <;> omega

/-- When comparison and arm order agree, selection is the corresponding
    unsigned extremum. The two arms agree on ties. -/
theorem Test.extremum_eval (test : Test) (yes no : Value) (fits : test.extremum? yes no = some op) :
    (Term.select test yes no).eval? input values = (do
      let a ← yes.eval? input values
      let b ← no.eval? input values
      return op.eval a b) := by
  unfold Test.extremum? at fits
  split at fits
  next found =>
    injection fits with eq
    subst op
    exact select_extremum test yes no false found
  next other =>
    split at fits
    next found =>
      injection fits with eq
      subst op
      exact select_extremum test yes no true found
    next => cases fits

private theorem Combine.left_identity (op : Combine) (x : UInt64) :
    op.eval op.identity x = x := by
  cases op
  case least | greatest =>
    apply UInt64.toNat_inj.mp
    simp only [Combine.least_nat,Combine.greatest_nat,Combine.identity,UInt64.toNat_not,UInt64.toNat_zero]
    have size : x.toNat < UInt64.size := x.toNat_lt
    omega
  all_goals simp [Combine.eval,Combine.apply,Combine.identity,IR.Bin.eval]

theorem Combine.comm (op : Combine) (a b : UInt64) : op.eval a b = op.eval b a := by
  cases op
  case least | greatest =>
    apply UInt64.toNat_inj.mp
    simp only [Combine.least_nat,Combine.greatest_nat,Nat.min_comm,Nat.max_comm]
  all_goals
    simp [Combine.eval,Combine.apply,IR.Bin.eval,UInt64.add_comm,UInt64.mul_comm,UInt64.xor_comm,UInt64.or_comm,UInt64.and_comm]

theorem Combine.assoc (op : Combine) (a b c : UInt64) :
    op.eval (op.eval a b) c = op.eval a (op.eval b c) := by
  cases op
  case least | greatest =>
    apply UInt64.toNat_inj.mp
    simp only [Combine.least_nat,Combine.greatest_nat,Nat.min_assoc,Nat.max_assoc]
  all_goals simp [Combine.eval,Combine.apply,IR.Bin.eval, UInt64.add_assoc, UInt64.mul_assoc, UInt64.xor_assoc,
    UInt64.or_assoc, UInt64.and_assoc]

/-- Grouped accumulators begin at the identity and join the live word only on commit. -/
theorem Combine.group_fold (op : Combine) (words : List UInt64) (initial : UInt64) :
    words.foldl op.eval initial = op.eval initial (words.foldl op.eval op.identity) := by
  letI : Std.Associative op.eval := ⟨op.assoc⟩
  have neutral : op.eval initial op.identity = initial := by rw [op.comm,op.left_identity]
  conv => lhs; rw [← neutral]
  exact List.foldl_assoc

/-- A width projection may shrink the identity. The first contribution
    gives the full and projected partials the same value. For zero laps
    the group driver skips the commit and keeps the entire live seed. -/
theorem Combine.projected_fold (op : Combine) (project : UInt64 → UInt64)
    (commutes : ∀ a b, project (op.eval a b) = op.eval (project a) (project b))
    (words : List UInt64) (fits : ∀ w ∈ words, project w = w) (initial : UInt64) :
    (if words.isEmpty then initial else
      op.eval initial (words.foldl (fun a b => project (op.eval a b)) (project op.identity))) =
      words.foldl op.eval initial := by
  let step := fun a b => project (op.eval a b)
  have rest (xs : List UInt64) (a : UInt64) (live : project a = a) (ok : ∀ x ∈ xs, project x = x) :
      xs.foldl step a = xs.foldl op.eval a := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      have fixed : project (op.eval a x) = op.eval a x := by
        rw [commutes,live,ok x (by simp)]
      simp only [List.foldl_cons,show step a x = op.eval a x from fixed]
      exact ih _ fixed fun v hv => ok v (by simp [hv])
  cases words with
  | nil => rfl
  | cons x xs =>
    have fixed := fits x (by simp)
    have first : step (project op.identity) x = x := by
      have eq := commutes op.identity x
      rw [op.left_identity, fixed] at eq
      simp [step,←eq, fixed]
    rw [op.group_fold]
    change op.eval initial (xs.foldl step (step (project op.identity) x)) =
      op.eval initial (xs.foldl op.eval (op.eval op.identity x))
    rw [first,op.left_identity,rest xs x fixed (fun v hv => fits v (by simp [hv]))]

/-- In a bitwise group, assignment to a narrower unsigned partial
    projects to its low bits. This also covers a general operand mask. -/
theorem Combine.masked_fold (op : Combine) (bitwise : op.isBitwise) (mask : UInt64)
    (words : List UInt64) (fits : ∀ w ∈ words, w &&& mask = w) (initial : UInt64) :
    (if words.isEmpty then initial else
      op.eval initial (words.foldl (fun a b => op.eval a b &&& mask) (op.identity &&& mask))) =
      words.foldl op.eval initial := by
  apply op.projected_fold (· &&& mask) _ words fits
  intro a b
  cases op <;> try contradiction
  all_goals
    apply UInt64.toBitVec_inj.mp
    ext k hk
    simp only [Combine.eval,Combine.apply,IR.Bin.eval,UInt64.toBitVec_and,UInt64.toBitVec_or,UInt64.toBitVec_xor,
      BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_xor]
    cases mask.toBitVec[k] <;> simp

/-- A partial extremum is either a bounded term or its local identity.
    Clamping the identity to the selected unsigned type commutes with
    both extrema. The caller's initial word stays wide through the join. -/
theorem Combine.extremum_fold (op : Combine) (extreme : op = .least ∨ op = .greatest)
    (cap : UInt64) (words : List UInt64) (fits : ∀ w ∈ words, w ≤ cap) (initial : UInt64) :
    let clip := Combine.least.eval cap
    (if words.isEmpty then initial else
      op.eval initial (words.foldl (fun a b => clip (op.eval a b)) (clip op.identity))) =
      words.foldl op.eval initial := by
  apply op.projected_fold (Combine.least.eval cap)
  · intro a b
    apply UInt64.toNat_inj.mp
    rcases extreme with rfl | rfl <;> simp only [Combine.least_nat,Combine.greatest_nat] <;> omega
  · intro x hx
    apply UInt64.toNat_inj.mp
    rw [Combine.least_nat,Nat.min_eq_right (UInt64.le_iff_toNat_le.mp (fits x hx))]

/-- A flag pack processes the complete prefix. The count guard implies
    a zero initial position and keeps every shift within a word. -/
theorem Plan.maskReduction_prefix (q : Plan p) {bits : Nat} {fold : FlagFold}
    {limit : UInt64} {start : Nat} (chosen : q.maskReduction? = some (bits,fold))
    (bound : q.limit = .lit limit) (covers : bits ≤ limit.toNat - start) :
    limit.toNat = bits ∧ start = 0 ∧ 0 < bits ∧ bits ≤ 64 := by
  unfold Plan.maskReduction? at chosen
  simp only [guard, bind, Option.bind] at chosen
  repeat' first | split at chosen | contradiction
  all_goals simp_all [pure] <;> omega

/-- The word cap of a flag and distinct positions below the shift modulus
    suffice to establish the pairwise premise of disjoint_pack. -/
theorem flag_shifts_disjoint (a b i j : UInt64) (ha : a.toNat ≤ 1) (hb : b.toNat ≤ 1)
    (hi : i.toNat < 64) (hj : j.toNat < 64) (ne : i ≠ j) :
    (a <<< i) &&& (b <<< j) = 0 := by
  have cases01 (x : UInt64) (h : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
    simp only [← UInt64.toNat_inj]
    change x.toNat = 0 ∨ x.toNat = 1
    omega
  rcases cases01 a ha with rfl | rfl <;> rcases cases01 b hb with rfl | rfl <;> try simp
  apply UInt64.toBitVec_inj.mp
  ext k hk
  simp [UInt64.toBitVec_shiftLeft,BitVec.getElem_shiftLeft']
  have : i.toNat ≠ j.toNat := fun h => ne (UInt64.toNat_inj.mp h)
  omega

private theorem Combine.disjoint (op : Combine) (packs : op.packsFlags) (a b : UInt64) (h : a &&& b = 0) :
    op.eval a b = a ||| b := by
  have h' : a.toBitVec &&& b.toBitVec = 0 := congrArg UInt64.toBitVec h
  apply UInt64.toBitVec_inj.mp
  cases op with
  | add => exact BitVec.add_eq_or_of_and_eq_zero _ _ h'
  | bor => rfl
  | mul | band | least | greatest => contradiction
  | xor =>
    change a.toBitVec ^^^ b.toBitVec = a.toBitVec ||| b.toBitVec
    ext i hi
    have dis := congrArg (fun (v : BitVec 64) => v[i]) h'
    simp only [BitVec.getElem_and, BitVec.getElem_xor,BitVec.getElem_or] at *
    cases hx : a.toBitVec[i] <;> cases hy : b.toBitVec[i] <;> simp_all

/-- Pack disjoint contributions even when the incoming word overlaps them. -/
theorem Combine.disjoint_pack (op : Combine) (packs : op.packsFlags) (words : List UInt64) (initial : UInt64)
    (hd : words.Pairwise fun a b => a &&& b = 0) :
    words.foldl op.eval initial = op.eval initial (words.foldl (· ||| ·) 0) := by
  have fold (xs : List UInt64) (hp : xs.Pairwise fun a b => a &&& b = 0) (acc : UInt64)
      (ha : ∀ a ∈ xs, acc &&& a = 0) : xs.foldl op.eval acc = xs.foldl (· ||| ·) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      rcases List.pairwise_cons.mp hp with ⟨hx,ht⟩
      simp only [List.foldl_cons, op.disjoint packs acc x (ha x (by simp))]
      apply ih ht
      intro y hy
      have distrib : (acc ||| x) &&& y = (acc &&& y) ||| (x &&& y) := by
        apply UInt64.toBitVec_inj.mp
        ext i hi
        simp only [UInt64.toBitVec_and,UInt64.toBitVec_or,BitVec.getElem_and,BitVec.getElem_or]
        cases y.toBitVec[i] <;> simp
      rw [distrib, hx y hy, ha y (by simp [hy])]
      rfl
  have zero : op.identity = 0 := by cases op <;> simp_all [Combine.identity,Combine.packsFlags]
  rw [op.group_fold, zero, fold words hd 0 (by simp)]

/-- Once two flag positions are disjoint, later intersections stay empty. -/
theorem disjoint_intersection (initial a b : UInt64) (rest : List UInt64) (distinct : a &&& b = 0) :
    (a :: b :: rest).foldl (· &&& ·) initial = 0 := by
  simp only [List.foldl_cons, UInt64.and_assoc, distinct, UInt64.and_zero]
  induction rest with
  | nil => rfl
  | cons x xs ih => simpa using ih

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

namespace Vive.Core.Loops.Lanes.Prefix

private theorem word32 (x : UInt64) (h : x.toNat < UInt32.size) : x.toUInt32.toUInt64 = x := by
  apply UInt64.toNat.inj
  simp only [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt h]

theorem prefixBinary_projects (op : Bin) (x y : UInt64) (a b : Nat) (hx : x.toNat ≤ a)
    (hy : y.toNat ≤ b) (hs : prefixBinary op a b) :
    (op.eval x.toUInt32.toUInt64 y.toUInt32.toUInt64).toUInt32 = (op.eval x y).toUInt32 := by
  cases op <;> simp [prefixBinary] at hs
  case shl =>
    have h : y.toNat < 32 := Nat.lt_of_le_of_lt hy hs
    have hy0 := word32 y (Nat.lt_trans h (by decide))
    have count : y % 64 < 32 := by
      simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, Nat.mod_eq_of_lt (show y.toNat < 64 by omega), h]
    rw [hy0]
    simp only [IR.Bin.eval,UInt64.toUInt32_shiftLeft _ _ count,UInt32.toUInt32_toUInt64]
  case shr =>
    rw [word32 x (Nat.lt_of_le_of_lt hx hs.1), word32 y (Nat.lt_trans (Nat.lt_of_le_of_lt hy hs.2) (by decide))]
  all_goals simp only [IR.Bin.eval,UInt64.toUInt32_add,UInt64.toUInt32_sub,UInt64.toUInt32_mul,UInt64.toUInt32_and,UInt64.toUInt32_or,UInt64.toUInt32_xor,UInt32.toUInt32_toUInt64]

variable (op : Combine) (read : Nat → UInt64)

private theorem idem (h : op = .least ∨ op = .greatest) (x : UInt64) :
    op.eval x x = x := by
  rcases h with rfl | rfl <;> apply UInt64.toNat_inj.mp
  all_goals simp

private theorem neutral (x : UInt64) : op.eval x op.identity = x :=
  (op.group_fold [] x).symm

/-- Each compare/select contributes one value in source order. -/
def ordered (seed : UInt64) : Nat → UInt64
  | 0 => seed
  | k+1 => op.eval (ordered seed k) (read k)

/-- Evaluate the shuffle positions as emitted. Subtraction on indices
    saturates at lane zero. -/
def round : Nat → Nat → UInt64
  | 0, j => read j
  | r+1, j => op.eval (round r j) (round r (j - 2^r))

private def ending : Nat → Nat → UInt64
  | 0, _ => op.identity
  | k+1, j => op.eval (ending k (j-1)) (read j)

variable (h : op = .least ∨ op = .greatest)

private theorem splitWindow (a b j : Nat) :
    ending op read (a + b) j = op.eval (ending op read a (j-b)) (ending op read b j) := by
  induction b generalizing j with
  | zero => simp [ending, neutral]
  | succ b ih =>
    have sub : j - 1 - b = j - (b + 1) := by omega
    rw [Nat.add_succ, ending, ih, sub, op.assoc, ending]

private theorem round_window (r j : Nat) : round op read r j = ending op read (2^r) j := by
  induction r generalizing j with
  | zero =>
    simp only [round, Nat.pow_zero, ending]
    rw [op.comm, neutral]
  | succ r ih =>
    rw [round, ih, ih, op.comm, ← splitWindow op read, Nat.pow_succ]
    congr 1
    omega

include h in
private theorem boundary (n : Nat) : ending op read (n+1) 0 = read 0 := by
  induction n with
  | zero => simp only [ending]; rw [op.comm, neutral]
  | succ n ih => rw [ending, Nat.zero_sub, ih, idem op h]

include h in
private theorem covers (seed : UInt64) (k j : Nat) (fits : j < k) :
    op.eval seed (ending op read k j) = ordered op read seed (j+1) := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rw [boundary op read h, ordered, ordered]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [ending, Nat.succ_sub_one, ← op.assoc, ih k (by omega)]
      rfl

include h in
/-- Every prefix, including the last value carried to the following group,
    equals the corresponding ordered fold. The suffix consumes the same
    word in either execution. -/
theorem carried (seed : UInt64) (r j : Nat) (fits : j < 2^r) :
    op.eval (round op read r j) seed = ordered op read seed (j+1) := by
  rw [op.comm, round_window op read, covers op read h seed _ _ fits]

/-- Each round composes the contiguous groups ending here and one
    stride earlier. Out-of-range positions receive the identity. -/
def network (pad : α) (compose : α → α → α) (read : Nat → α) : Nat → Nat → α
  | 0, j => read j
  | r+1, j => compose (network pad compose read r j)
      (if j < 2^r then pad else network pad compose read r (j-2^r))

/-- An earlier group acts on the incoming state first. The state at every active
    position is fixed by the source transition, even for noncommuting updates. -/
theorem network_ordered (act : α → β → β) (state : Nat → β) (read : Nat → α)
    (ordered : ∀ i, i < n → act (read i) (state i) = state (i+1))
    (padded : act pad (state 0) = state 0)
    (comp : ∀ a b x, act (compose a b) x = act a (act b x))
    (r j : Nat) (live : j < n) :
    act (network pad compose read r j) (state (j+1-2^r)) = state (j+1) := by
  induction r generalizing j with
  | zero => simpa [network] using ordered j live
  | succ r ih =>
    rw [network, comp, Nat.pow_succ]
    split
    · have h := ih j live
      rw [show j+1-2^r = 0 by omega] at h
      rw [show j+1-2^r*2 = 0 by omega, padded, h]
    · rw [show j+1-2^r*2 = j-2^r+1-2^r by omega, ih _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) live),
          show j-2^r+1 = j+1-2^r by omega, ih j live]

/-- The byte shuffles fill lanes before the first input with the
    identity. This also works for non-idempotent operators such as XOR. -/
abbrev paddedRound := network op.identity op.eval read

theorem padded_carried (seed : UInt64) (r j : Nat) (fits : j < 2^r) :
    op.eval (paddedRound op read r j) seed = ordered op read seed (j+1) := by
  let step := ordered op read seed
  have result := network_ordered op.eval step read
    (fun i _ => op.comm _ _) (op.left_identity seed) op.assoc r j fits
  simpa only [step, show j+1-2^r = 0 by omega, ordered] using result

/-- A zero-filled OR scan on complemented inputs implements AND, with
    a complemented carry and complemented publication mask. -/
theorem complemented_and (seed : UInt64) (n : Nat) :
    ~~~(ordered .band read seed n) = ordered .bor (fun j => ~~~(read j)) (~~~seed) n := by
  have flip (x y : UInt64) : ~~~(x &&& y) = (~~~x) ||| (~~~y) := by bv_decide
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ordered, Combine.eval, Combine.apply, IR.Bin.eval]
    rw [flip, ih]

/-- When comparing the incoming lanes with the carry yields no improvement,
    there is one value for every prefix in the group. -/
theorem unchanged (seed : UInt64) (n : Nat)
    (noImprovement : ∀ i, i < n → op.eval seed (read i) = seed) :
    ordered op read seed n = seed := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ordered, ih (fun i hi => noImprovement i (by omega)), noImprovement n (by omega)]

end Vive.Core.Loops.Lanes.Prefix

namespace Vive.Core.Loops.Lanes.Prefix.Narrow
open IR
private def supported (op : Bin) : Bool :=
  op matches .add | .sub | .mul | .band | .bor | .xor

private def widthOK (layout : ByteLayout) : Prop :=
  layout = .u8 ∨ layout = .u16le ∨ layout = .u32le ∨ layout = .u64le

private def low (layout : ByteLayout) (v : UInt64) := v &&& layout.maxValue

private theorem truncation (x mask divisor : UInt64) (bits : Nat)
    (h : mask.toNat = 2^bits - 1) (d : divisor.toNat = 2^bits) :
    x &&& mask = x % divisor := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_mod, h, d, Nat.and_two_pow_sub_one_eq_mod]

private theorem low8 (x : UInt64) : low .u8 x = x.toUInt8.toUInt64 := by
  rw [UInt64.toUInt64_toUInt8]
  exact truncation x 255 256 8 rfl rfl

private theorem low16 (x : UInt64) : low .u16le x = x.toUInt16.toUInt64 := by
  rw [UInt64.toUInt64_toUInt16]
  exact truncation x 65535 65536 16 rfl rfl

private theorem low32 (x : UInt64) : low .u32le x = x.toUInt32.toUInt64 := by
  rw [UInt64.toUInt64_toUInt32]
  exact truncation x 4294967295 4294967296 32 rfl rfl

private theorem low64 (x : UInt64) : low .u64le x = x := by
  change x &&& (~~~0) = x
  simp

theorem lowOp (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (valid : supported op) (a b : UInt64) :
    low layout (op.eval (low layout a) (low layout b)) = low layout (op.eval a b) := by
  rcases w with rfl | rfl | rfl | rfl <;> cases op <;> simp [supported] at valid
  all_goals simp only [IR.Bin.eval, low8, low16, low32, low64,
    UInt64.toUInt8_add, UInt64.toUInt8_sub, UInt64.toUInt8_mul, UInt64.toUInt8_and, UInt64.toUInt8_or, UInt64.toUInt8_xor, UInt8.toUInt8_toUInt64,
    UInt64.toUInt16_add, UInt64.toUInt16_sub, UInt64.toUInt16_mul, UInt64.toUInt16_and, UInt64.toUInt16_or, UInt64.toUInt16_xor, UInt16.toUInt16_toUInt64,
    UInt64.toUInt32_add, UInt64.toUInt32_sub, UInt64.toUInt32_mul, UInt64.toUInt32_and, UInt64.toUInt32_or, UInt64.toUInt32_xor, UInt32.toUInt32_toUInt64]

private def operand (op : Bin) (x : UInt64) :=
  if op matches .sub then -x else x

private def initial (op : Bin) (first : UInt64) : UInt64 :=
  match op with
  | .sub => first + first
  | .mul => 1
  | .band => ~~~0
  | _ => 0

private theorem normalized (op : Bin) (hop : Combine.forScan? op = some c) (a b : UInt64) :
    c.eval a (operand op b) = op.eval a b := by
  cases op <;> simp [Combine.forScan?,Combine.ofBin?] at hop <;> subst c <;>
    simp [operand,Combine.eval,Combine.apply,IR.Bin.eval,UInt64.sub_eq_add_neg]

private theorem isSupported (op : Bin) (hop : Combine.forScan? op = some c) : supported op := by
  cases op <;> simp [Combine.forScan?,Combine.ofBin?] at hop <;> rfl

theorem initialStep (op : Bin) (valid : supported op) (x : UInt64) :
    op.eval (initial op x) x = x := by
  cases op <;> simp [supported] at valid <;>
    simp [initial,IR.Bin.eval,UInt64.add_sub_cancel]

private theorem lowAgain (layout : ByteLayout) (x : UInt64) :
    low layout (low layout x) = low layout x := by simp [low,UInt64.and_assoc]

private theorem lowCombine (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (a b : UInt64) :
    low layout (c.eval (low layout a) (low layout b)) = low layout (c.eval a b) := by
  cases op <;> simp [Combine.forScan?,Combine.ofBin?] at hop <;> subst c
  case add | sub => exact lowOp layout w .add rfl a b
  case mul => exact lowOp layout w .mul rfl a b
  case band => exact lowOp layout w .band rfl a b
  case bor => exact lowOp layout w .bor rfl a b
  case xor => exact lowOp layout w .xor rfl a b

/-- Narrow the carrier after every source update. -/
def orderedLow (layout : ByteLayout) (op : Bin) (read : Nat → UInt64) (seed : UInt64) : Nat → UInt64
  | 0 => low layout seed
  | n+1 => low layout (op.eval (orderedLow layout op read seed n) (read n))

private theorem orderedProjects (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (read : Nat → UInt64) (seed : UInt64) (n : Nat) :
    low layout (ordered c (fun i => operand op (read i)) seed n) = orderedLow layout op read seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ordered,orderedLow,normalized op hop]
    conv => lhs; rw [← lowOp layout w op (isSupported op hop)]
    conv => rhs; rw [← lowOp layout w op (isSupported op hop)]
    rw [← ih,lowAgain]

/-- At ordinal zero, starting with this seed publishes the original
    first cell. The general carry theorem covers all other starts. -/
theorem firstCell (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (read : Nat → UInt64) :
    orderedLow layout op read (initial op (read 0)) 1 = low layout (read 0) := by
  rw [← orderedProjects layout w op hop,ordered,ordered,normalized op hop,initialStep op (isSupported op hop)]

/-- The native shuffle and its identity lanes always have the cell's width. -/
abbrev roundLow (layout : ByteLayout) (c : Combine) (read : Nat → UInt64) :=
  network (low layout c.identity) (fun x y => low layout (c.eval x y)) (low layout ∘ read)

private theorem roundProjects (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (read : Nat → UInt64) (r j : Nat) :
    roundLow layout c read r j = low layout (paddedRound c read r j) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    unfold paddedRound roundLow at ih ⊢
    rw [network, network, ih]
    by_cases h : j < 2^r
    · rw [if_pos h,if_pos h,lowCombine layout w op hop]
    · rw [if_neg h,if_neg h,ih,lowCombine layout w op hop]

/-- The last lane supplies the next tile's incoming state. -/
theorem modularCarry (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (read : Nat → UInt64) (seed : UInt64)
    (r j : Nat) (fits : j < 2^r) :
    low layout (c.eval (roundLow layout c (fun i => operand op (read i)) r j) (low layout seed)) =
      orderedLow layout op read seed (j+1) := by
  rw [roundProjects layout w op hop,lowCombine layout w op hop,padded_carried _ _ _ _ _ fits,
    orderedProjects layout w op hop]

/-- A fixed operand can replace the stream after the first input cell. -/
def fixedInput (op : Bin) (first cell : UInt64) : Nat → UInt64
  | 0 => first
  | _+1 => operand op cell

private theorem fixedProjects (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (first cell : UInt64) (n : Nat) :
    low layout (ordered c (fixedInput op first cell) c.identity (n+1)) =
      orderedLow layout op (fun _ => cell) first n := by
  induction n with
  | zero => simp [ordered,orderedLow,fixedInput,c.left_identity]
  | succ n ih =>
    rw [ordered,orderedLow,fixedInput,normalized op hop]
    conv => lhs; rw [← lowOp layout w op (isSupported op hop)]
    conv => rhs; rw [← lowOp layout w op (isSupported op hop)]
    rw [← ih,lowAgain]

theorem fixedCarry (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (first cell : UInt64)
    (r j : Nat) (fits : j < 2^r) :
    low layout (c.eval (roundLow layout c (fixedInput op first cell) r j) (low layout c.identity)) =
      orderedLow layout op (fun _ => cell) first j := by
  rw [roundProjects layout w op hop,lowCombine layout w op hop,padded_carried _ _ _ _ _ fits,
    fixedProjects layout w op hop]

/-- Invert the first update so that the entire tile uses one operand.
    A constant subtraction is addition of its negated operand. -/
theorem fixedSeed (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (ok : op = .add ∨ op = .xor) (first cell : UInt64) (n : Nat) :
    orderedLow layout op (fun _ => cell) (if op matches .add then first - cell else first ^^^ cell) (n+1) =
      orderedLow layout op (fun _ => cell) first n := by
  induction n with
  | zero =>
    rcases ok with rfl | rfl
    · rw [if_pos rfl,← orderedProjects layout w .add (c:=.add) rfl]
      simp [ordered,orderedLow,Combine.eval,Combine.apply,IR.Bin.eval,operand,UInt64.sub_add_cancel]
    · rw [if_neg (by decide),← orderedProjects layout w .xor (c:=.xor) rfl]
      simp [ordered,orderedLow,Combine.eval,Combine.apply,IR.Bin.eval,operand,UInt64.xor_assoc]
  | succ n ih => rw [orderedLow,ih,orderedLow]

/-- A complete tile with even width needs no carry broadcast for constant XOR. -/
theorem xorCarry (layout : ByteLayout) (w : widthOK layout)
    (cell seed : UInt64) (n : Nat) (even : n % 2 = 0) :
    orderedLow layout .xor (fun _ => cell) seed n = low layout seed := by
  rw [← orderedProjects layout w .xor (c:=.xor) rfl]
  have pairs (k : Nat) : ordered .xor (fun _ => cell) seed (2*k) = seed := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1)=2*k+1+1 by omega,ordered,ordered,ih]
      simp [Combine.eval,Combine.apply,IR.Bin.eval,UInt64.xor_assoc]
  change low layout (ordered .xor (fun _ => cell) seed n) = low layout seed
  rw [show n=2*(n/2) by omega,pairs]

end Vive.Core.Loops.Lanes.Prefix.Narrow


namespace Vive.Core.Loops.Lanes.Prefix

private def extremum (largest : Bool) : Combine := if largest then .greatest else .least

/-- The source compares two biased keys and publishes one original cell. -/
def selectBy (largest : Bool) (bias a b : UInt64) : UInt64 :=
  if (a ^^^ bias) < (b ^^^ bias) then (if largest then b else a) else (if largest then a else b)

private theorem encodeChoice (largest : Bool) (bias a b : UInt64) :
    (selectBy largest bias a b) ^^^ bias = (extremum largest).eval (a ^^^ bias) (b ^^^ bias) := by
  cases largest <;> by_cases h : (a ^^^ bias) < (b ^^^ bias) <;>
    simp [selectBy,extremum,h,Combine.eval,Combine.apply]

/-- Fitting the incoming word and bias at entry suffices for all keys. -/
theorem keyFits (mask a b : UInt64) (ha : a &&& mask = a) (hb : b &&& mask = b) :
    (a ^^^ b) &&& mask = a ^^^ b := by
  have distrib : (a ^^^ b) &&& mask = (a &&& mask) ^^^ (b &&& mask) := by
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro bit
    simp only [UInt64.toNat_and, UInt64.toNat_xor, Nat.testBit_xor, Nat.testBit_and]
    cases mask.toNat.testBit bit <;> simp
  rw [distrib,ha,hb]

def orderedBy (largest : Bool) (bias : UInt64) (read : Nat → UInt64) (seed : UInt64) : Nat → UInt64
  | 0 => seed
  | n+1 => selectBy largest bias (orderedBy largest bias read seed n) (read n)

private theorem keyOrder (largest : Bool) (bias : UInt64) (read : Nat → UInt64) (seed : UInt64) (n : Nat) :
    ordered (extremum largest) (fun i => read i ^^^ bias) (seed ^^^ bias) n =
      orderedBy largest bias read seed n ^^^ bias := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ordered,orderedBy,encodeChoice,ih]

theorem keyedCarry (largest : Bool) (bias : UInt64) (read : Nat → UInt64) (seed : UInt64)
    (r j : Nat) (fits : j < 2^r) :
    (extremum largest).eval (paddedRound (extremum largest) (fun i => read i ^^^ bias) r j)
        (seed ^^^ bias) ^^^ bias = orderedBy largest bias read seed (j+1) := by
  rw [padded_carried _ _ _ _ _ fits,keyOrder]
  simp [UInt64.xor_assoc]
end Vive.Core.Loops.Lanes.Prefix

namespace Vive.Core.Loops.Lanes.Prefix.Predicate

theorem follow_apply (a b : Transfer) (x : UInt64) :
    (a.follow b).apply x = a.apply (b.apply x) := by
  apply UInt64.toNat_inj.mp
  simp only [Transfer.follow, Transfer.apply, UInt64.toNat_xor, UInt64.toNat_and,
    Nat.and_xor_distrib_left, Nat.xor_assoc, Nat.and_assoc]

abbrev Bit (x : UInt64) := x = 0 ∨ x = 1

theorem bit_of_bound (h : x.toNat ≤ 1) : Bit x := by
  simp only [Bit, ← UInt64.toNat_inj, UInt64.reduceToNat]
  omega

private theorem low_bit (layout : ByteLayout) : layout.maxValue &&& 1 = 1 := by cases layout <;> decide

theorem sample_apply (layout : ByteLayout) (hx : Bit x) (h₀ : Bit zero) (h₁ : Bit one) :
    (sample layout zero one).apply x = if x = 0 then zero else one := by
  rcases hx with rfl | rfl
  · simp [Transfer.apply, sample]
  simp only [Transfer.apply, sample, UInt64.and_assoc, low_bit]
  rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> decide

/-- A raw first cell may have high bits. Evaluate the second update on
    that cell and stop propagation at both positions. -/
def input? (layout : ByteLayout) (first : Option UInt64)
    (eval : Nat → UInt64 → Option UInt64) (i : Nat) : Option Transfer :=
  match first,i with
  | some x,0 => some ⟨x,0⟩
  | some x,1 => (eval 1 x).map fun y => ⟨y,0⟩
  | _,_ => do return sample layout (← eval i 0) (← eval i 1)

def ordered? (first : Option UInt64) (eval : Nat → UInt64 → Option UInt64) (seed : UInt64) : Nat → Option UInt64
  | 0 => some seed
  | i+1 => if i = 0 ∧ first.isSome then first else (ordered? first eval seed i).bind (eval i)

private def state (t : Nat → Transfer) (seed : UInt64) : Nat → UInt64
  | 0 => seed
  | i+1 => (t i).apply (state t seed i)

private theorem regular (layout : ByteLayout) {f : UInt64 → Option UInt64} {t : Transfer}
    (ready : (do return sample layout (← f 0) (← f 1)) = some t)
    (bound : ∀ x, Bit x → ∀ y, f x = some y → Bit y) (bit : Bit x) :
    f x = some (t.apply x) ∧ Bit (t.apply x) := by
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at ready
  obtain ⟨a,h,b,k,rfl⟩ := ready
  have low := bound 0 (.inl rfl) a h
  have high := bound 1 (.inr rfl) b k
  rw [sample_apply layout bit low high]
  rcases bit with rfl | rfl <;> simp [h,k,low,high]

/-- Every live lane and the carry into the next tile follow the scalar
    recurrence. A sample need only succeed on the states the shuffle uses. -/
theorem prefixResult (layout : ByteLayout) (first : Option UInt64)
    (f : Nat → UInt64 → Option UInt64) (seed : UInt64)
    (entry : first.isSome ∨ Bit seed)
    (bound : ∀ i, i < n → ∀ x, Bit x ∨ first = some x → ∀ y, f i x = some y → Bit y)
    (read : Nat → Transfer) (prepared : ∀ i, i < n → input? layout first f i = some (read i))
    (live : j < n) (fits : j < 2^r) :
    let out := (network ⟨0,layout.maxValue⟩ Transfer.follow read r j).apply (seed &&& layout.maxValue)
    ordered? first f seed (j+1) = some out ∧ (j ≠ 0 ∨ first = none → Bit out) := by
  let prev := seed &&& layout.maxValue
  let v := state read prev
  have exactLane (i) (hi : i < n) :
      ordered? first f seed (i+1) = some (v (i+1)) ∧ (i ≠ 0 ∨ first = none → Bit (v (i+1))) := by
    induction i with
    | zero =>
      have h := prepared 0 hi
      cases first with
      | some x =>
        have raw : read 0 = ⟨x,0⟩ := (Option.some.inj h).symm
        simp [ordered?,v,state,raw,Transfer.apply]
      | none =>
        have bit : Bit seed := by simpa using entry
        have full : prev = seed := by rcases bit with a | a <;> simp [prev,a,UInt64.and_comm 1,low_bit]
        obtain ⟨same,small⟩ := regular layout h (fun x hx => bound 0 hi x (.inl hx)) bit
        simpa [ordered?,v,state,full] using And.intro same small
    | succ i ih =>
      obtain ⟨last,bit⟩ := ih (by omega)
      have h := prepared (i+1) hi
      have step : f (i+1) (v (i+1)) = some (v (i+2)) ∧ Bit (v (i+2)) := by
        by_cases exception : i = 0 ∧ first.isSome
        · rcases exception with ⟨rfl,has⟩
          obtain ⟨x,rfl⟩ := Option.isSome_iff_exists.mp has
          obtain ⟨y,got,tr⟩ := Option.map_eq_some.mp h
          have one : v 1 = x := (Option.some.inj last).symm
          have two : v 2 = y := by simp [v,state,←tr,Transfer.apply]
          rw [one,two]
          exact ⟨got,bound 1 hi x (.inr rfl) y got⟩
        · have before : i ≠ 0 ∨ first = none := by cases first <;> simp_all
          apply regular layout _ (fun x hx => bound (i+1) hi x (.inl hx)) (bit before)
          cases first <;> cases i <;> first | exact h | simp at exception
      rw [ordered?,if_neg (by simp),last]
      exact ⟨step.1,fun _ => step.2⟩
  have neutral : (Transfer.mk 0 layout.maxValue).apply (v 0) = v 0 := by
    simp [v,state,prev,Transfer.apply,UInt64.and_comm layout.maxValue,UInt64.and_assoc]
  have lane := network_ordered Transfer.apply v read (fun _ _ => rfl) neutral follow_apply r j live
  rw [show j+1-2^r = 0 by omega] at lane
  simpa only [← lane,v,state,prev] using exactLane j live

end Vive.Core.Loops.Lanes.Prefix.Predicate
