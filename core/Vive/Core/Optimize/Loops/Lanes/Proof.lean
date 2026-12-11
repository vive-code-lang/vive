-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.ArithmeticProofs
import Vive.Core.Optimize.Loops.Lanes.Body
import Vive.Core.Optimize.Loops.Lanes.PrefixProof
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

end Vive.Core.Loops.Lanes
