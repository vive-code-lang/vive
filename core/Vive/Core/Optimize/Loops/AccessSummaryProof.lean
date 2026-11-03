-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.AccessSummary
import Vive.Core.StoredWordBounds
import Vive.Core.CopyBytes.Writes

namespace Vive.Core.Loops.AccessSummary
open Reference

def Index.start (i : Index) (inputs : Nat → UInt64) : Nat :=
  ((i.input.map inputs).getD 0).toNat + i.offset

def Index.value (i : Index) (inputs : Nat → UInt64) : UInt64 :=
  (i.input.map inputs).getD 0 + i.offset.toUInt64

/-- Address projection denotes ordinary wrapping Core addition. The caller's
    full-span guard licenses the mathematical offset used by its schedule. -/
theorem Index.value_fits (i : Index) (inputs : Nat → UInt64)
    (fits : i.start inputs + width ≤ extent) (small : extent < UInt64.size) :
    (i.value inputs).toNat = i.start inputs := by
  have bound : i.start inputs < UInt64.size := by omega
  unfold Index.start at bound ⊢
  have offset : i.offset < UInt64.size := by omega
  change (((i.input.map inputs).getD 0) + UInt64.ofNat i.offset).toNat = _
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' offset, Nat.mod_eq_of_lt bound]

def Word.Holds (w : Word) (inputs : Nat → UInt64) (x : UInt64) : Prop :=
  x.toNat ≤ w.maximum ∧ ∀ i, w.index = some i → i.value inputs = x

theorem Index.value_shift (i : Index) (inputs : Nat → UInt64) (k : UInt64) :
    (i.shift k.toNat).value inputs = i.value inputs + k := by
  change _ + UInt64.ofNat (i.offset + k.toNat) = _ + UInt64.ofNat i.offset + k
  rw [UInt64.ofNat_add,UInt64.ofNat_toNat,UInt64.add_assoc]
  rfl

theorem Word.join_holds {a b : Word} (source : a.Holds inputs x ∨ b.Holds inputs x) :
    (a.join b).Holds inputs x := by
  constructor
  · rcases source with h | h
    · exact Nat.le_trans h.1 (Nat.le_max_left ..)
    · exact Nat.le_trans h.1 (Nat.le_max_right ..)
  · intro i chosen
    by_cases equal : a.index = b.index
    · have old : a.index = some i := by simpa [Word.join,equal] using chosen
      exact source.elim (fun h => h.2 _ old) fun h => h.2 _ (equal.symm.trans old)
    · simp [Word.join,equal] at chosen

theorem Word.constant_sound {w : Word} (valid : w.Holds inputs x) (known : w.constant? = some k) : k = x := by
  obtain ⟨cap,index⟩ := valid
  cases row : w.index with
  | none => simp [Word.constant?,row] at known
  | some i =>
    cases i with
    | mk origin n =>
      cases origin with
      | some j => simp [Word.constant?,row] at known
      | none =>
        have actual := index _ row
        have eq : n.toUInt64 = k := by simpa [Word.constant?,row] using known
        exact eq.symm.trans (by simpa [Index.value] using actual)

theorem Word.binary_upper {a b : Word} {op : Bin} (left : a.Holds inputs x) (right : b.Holds inputs y) :
    (op.eval x y).toNat ≤ (a.binary op b).maximum := by
  have bound := StoredWord.binaryUpper_sound (fn := op) left.1 right.1
    (fun k h => Word.constant_sound left h) (fun k h => Word.constant_sound right h)
  cases h : a.constant? with
  | none => simpa [Word.binary,h] using bound
  | some u =>
    cases j : b.constant? with
    | none => simpa [Word.binary,h,j] using bound
    | some v =>
      rw [Word.constant_sound left h] at h
      rw [Word.constant_sound right j] at j
      simp [Word.binary,h,j,Word.literal,Id.run]

theorem Word.binary_holds {a b : Word} {op : Bin} (left : a.Holds inputs x) (right : b.Holds inputs y) :
    (a.binary op b).Holds inputs (op.eval x y) := by
  refine ⟨Word.binary_upper left right,?_⟩
  intro i chosen
  cases ha : a.constant? with
  | none =>
    cases hb : b.constant? with
    | none => cases op <;> simp [Word.binary,ha,hb] at chosen
    | some k =>
      have ky := Word.constant_sound right hb
      cases op <;> try {simp [Word.binary,ha,hb] at chosen; done}
      cases old : a.index with
      | none => simp [Word.binary,ha,hb,old] at chosen
      | some j =>
        have ji : j.shift k.toNat = i := by simpa [Word.binary,ha,hb,old] using chosen
        rw [← ji,Index.value_shift,left.2 _ old,ky]
        rfl
  | some k =>
    have kx := Word.constant_sound left ha
    cases hb : b.constant? with
    | some l =>
      have ly := Word.constant_sound right hb
      have eq : (⟨none,(op.eval k l).toNat⟩ : Index) = i := by
        simpa [Word.binary,ha,hb,Word.literal] using chosen
      simp [←eq,Index.value,kx,ly]
    | none =>
      cases op <;> try {simp [Word.binary,ha,hb] at chosen; done}
      cases old : b.index with
      | none => simp [Word.binary,ha,hb,old] at chosen
      | some j =>
        have ji : j.shift k.toNat = i := by simpa [Word.binary,ha,hb,old] using chosen
        rw [← ji,Index.value_shift,right.2 _ old,kx,UInt64.add_comm]
        rfl

theorem Word.compare_sound {a b : Word} {cmp : Cmp} (left : a.Holds inputs x) (right : b.Holds inputs y)
    (picked : Word.compare? cmp a b = some taken) : cmp.eval x y = taken := by
  cases ha : a.constant? with
  | some k =>
    have kx := Word.constant_sound left ha
    cases hb : b.constant? with
    | some l => simpa [Word.compare?,ha,hb,kx,Word.constant_sound right hb] using picked
    | none =>
      by_cases above : b.maximum < k.toNat
      · have out : false = taken := by simpa [Word.compare?,ha,hb,above] using picked
        have less : y.toNat < x.toNat := by simpa [kx] using Nat.lt_of_le_of_lt right.1 above
        cases cmp <;> simp [← out,IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,← UInt64.toNat_inj] <;> omega
      · simp [Word.compare?,ha,hb,above] at picked
  | none =>
    cases hb : b.constant? with
    | some l =>
      by_cases below : a.maximum < l.toNat
      · have less : x.toNat < y.toNat := by simpa [Word.constant_sound right hb] using Nat.lt_of_le_of_lt left.1 below
        cases cmp <;> simp_all [Word.compare?,IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,← UInt64.toNat_inj] <;> omega
      · simp [Word.compare?,ha,hb,below] at picked
    | none =>
      by_cases same : a.index = b.index
      · cases ai : a.index with
        | none => simp [Word.compare?,ha,hb,ai] at picked
        | some i =>
          have bi := same.symm.trans ai
          have xy := (left.2 _ ai).symm.trans (right.2 _ bi)
          cases cmp <;> simp_all [Word.compare?,IR.Cmp.eval]
      · simp [Word.compare?,ha,hb,same] at picked

theorem Word.refine_holds {a b : Word} {edge : IR.WordRelation} (left : a.Holds inputs x) (right : b.Holds inputs y)
    (related : edge.holds x.toNat y.toNat) : (a.refine edge b).Holds inputs x := by
  refine ⟨Nat.le_min.mpr ⟨left.1,?_⟩,left.2⟩
  apply Nat.le_trans (IR.WordRelation.upper_sound related x.toNat_lt)
  have cap := right.1
  cases edge <;> simp [IR.WordRelation.upperBound] <;> omega

/-- A joined select retains only a shared word identity. A select expressing
    unsigned minimum also inherits the tighter of the two operand bounds. -/
theorem Word.select_holds (read : Arg → Word) (value : Arg → UInt64)
    (valid : ∀ a, (read a).Holds inputs (value a)) :
    (Word.select read cmp x y yes no).Holds inputs
      (value (if cmp.eval (value x) (value y) then yes else no)) := by
  cases known : Word.compare? cmp (read x) (read y) with
  | some taken =>
    have choice := Word.compare_sound (valid x) (valid y) known
    simpa [Word.select,known,choice] using valid (if taken then yes else no)
  | none =>
    let v := value (if cmp.eval (value x) (value y) then yes else no)
    have joined : ((read yes).join (read no)).Holds inputs v := by
      apply Word.join_holds
      cases e : cmp.eval (value x) (value y) <;> simp [v,e,valid]
    by_cases small : StoredWord.selectsMin cmp x y yes no = true
    · obtain ⟨ordered,sameYes,sameNo⟩ : (cmp = .lt ∨ cmp = .le) ∧ yes = x ∧ no = y := by
        cases cmp <;> simp [StoredWord.selectsMin] at small ⊢ <;> exact small
      subst yes
      subst no
      have eq : v.toNat = min (value x).toNat (value y).toNat := by
        rcases ordered with rfl | rfl <;>
          simp only [v,IR.Cmp.eval,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] <;>
          split <;> omega
      refine ⟨?_,by simpa [Word.select,known,small,v] using joined.2⟩
      change v.toNat ≤ (Word.select read cmp x y x y).maximum
      rw [eq]
      have left := (valid x).1
      have right := (valid y).1
      simp [Word.select,known,small]
      omega
    · simpa [Word.select,known,small,v] using joined

/-- The source table's checked width bounds a variable result. A constant
    subscript retains the precise source element, and both cases take the
    successful reference edge with the original memory. -/
theorem table_lookup (w : Word) (holds : w.Holds inputs x)
    (issued : w.lookup? table = some result) (read : readArg slots (.reg i) = .ok x)
    (width : ∀ (j : Nat) (v : UInt64), table.words[j]? = some v → v.toNat < 2^table.width.bits) :
    ∃ v, runOp policy slots mem (.lookup i table) = .ok ⟨true,slots.set! i (some (.word v)),mem⟩ ∧
      result.Holds inputs v := by
  by_cases fits : w.maximum < table.words.size
  · have inside := Nat.lt_of_le_of_lt holds.1 fits
    let v := table.words[x.toNat]'inside
    have found : table.words[x.toNat]? = some v := Array.getElem?_eq_getElem inside
    refine ⟨v,by simp [runOp,read,found,bind,Except.bind,pure,Except.pure],?_⟩
    cases known : w.constant? with
    | none =>
      have out : result = ⟨none,2^table.width.bits-1⟩ := by simpa [Word.lookup?,fits,known] using issued.symm
      rw [out]
      exact ⟨Nat.le_pred_of_lt (width _ _ found),fun _ h => by contradiction⟩
    | some k =>
      have eq := Word.constant_sound holds known
      subst k
      have out : result = .literal v := by simpa [Word.lookup?,fits,known,found] using issued.symm
      rw [out]
      refine ⟨Nat.le_refl _,?_⟩
      intro idx same
      have h : idx = ⟨none,v.toNat⟩ := by simpa [Word.literal] using same.symm
      simp [h,Index.value]
  · simp [Word.lookup?,fits] at issued

/-- The original store publishes exactly the original field bytes. Both the
    projected address guard and the independently propagated value bound are
    necessary for that call edge to complete successfully. -/
theorem store_at_checked_index {idx : Index} (view : readByteView s slot = .ok dst)
    (address : readArg s a = .ok (idx.value inputs)) (value : readArg s b = .ok v)
    (fits : idx.start inputs + layout.bytes ≤ dst.length) (small : dst.length < UInt64.size)
    (upper : v.toNat ≤ maximum) (narrow : maximum ≤ layout.maxValue.toNat) :
    runOp policy s mem (.byteStore slot a b layout) = .ok ⟨true,s,
      {mem with regions := mem.regions.set! dst.region (CopyBytes.writeBytes mem.regions[dst.region]!
        (dst.start + idx.start inputs) (fun lane => (v >>> (layout.shiftAt lane).toUInt64).toUInt8) layout.bytes)}⟩ := by
  have logical := idx.value_fits inputs fits small
  have representable := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (Nat.le_trans upper narrow))
  simp only [runOp,view,address,value,bind,Except.bind,logical,decide_eq_false (Nat.not_lt.mpr fits),
    decide_eq_false representable,Bool.false_or,Bool.false_eq_true,if_false]
  cases layout <;> simp [CopyBytes.writeBytes,ByteLayout.bytes,Std.Range.forIn_eq_forIn_range',
    List.range',Id.run,bind,pure,Except.pure,Except.bind]

theorem load_at_checked_index {idx : Index} (view : readByteView s slot = .ok src)
    (address : readArg s a = .ok (idx.value inputs))
    (fits : idx.start inputs + layout.bytes ≤ src.length) (small : src.length < UInt64.size) :
    runOp policy s mem (.byteLoad dst slot a layout) = .ok ⟨true,
      s.set! dst (some (.word (src.wordAt mem (idx.start inputs) layout))),mem⟩ := by
  have logical := idx.value_fits inputs fits small
  simp [runOp,view,address,logical,Nat.not_lt.mpr fits,bind,Except.bind,pure,Except.pure]

/-- A checked store followed by the callee's successful return produces the
    precise original bytes and live-outs in the reference machine. This is
    the terminal segment of a fitted pixel writer. -/
theorem store_return {idx : Index} (f : Machine.Frame)
    (site : f.proc.code[f.pc]? = some (.step (.byteStore slot a b layout) yes no))
    (exit : f.proc.code[yes]? = some (.ret true)) (view : readByteView f.slots slot = .ok dst)
    (address : readArg f.slots a = .ok (idx.value inputs)) (value : readArg f.slots b = .ok v)
    (fits : idx.start inputs + layout.bytes ≤ dst.length) (small : dst.length < UInt64.size)
    (upper : v.toNat ≤ maximum) (narrow : maximum ≤ layout.maxValue.toNat) :
    Machine.exec graph policy 2 f [] mem = .ok (.returned true f.slots,
      {mem with regions := mem.regions.set! dst.region (CopyBytes.writeBytes mem.regions[dst.region]!
        (dst.start + idx.start inputs) (fun lane => (v >>> (layout.shiftAt lane).toUInt64).toUInt8) layout.bytes)}) := by
  have raw := store_at_checked_index (policy := policy) (mem := mem) view address value fits small upper narrow
  simp [Machine.exec,Machine.advance,site,raw,exit,bind,Except.bind,pure,Except.pure]

/-- Execute the original step and retain its exact result. A completed
    nested call is one source step of its caller, including its memory and
    restored slots. The schedule's guards discharge the per-step obligations. -/
def execute (step : α → Except String (Sum (Bool × β) α)) : Nat → α → Option (Bool × β)
  | 0,_ => none
  | n+1,s => match step s with
    | .ok (.inl result) => some result
    | .ok (.inr next) => execute step n next
    | .error _ => none

def Control.Agrees (c : Control p) (pc : α → Nat) (step : α → Except String (Sum (Bool × β) α)) :=
  ∀ s edges, Choice.edges p c.choices (pc s) = some edges →
    match step s with
    | .ok (.inl (ok,_)) => edges = [] ∧ p.code[pc s]? = some (.ret ok)
    | .ok (.inr next) => pc next ∈ edges
    | .error _ => False

/-- Every guarded original execution has a successful result within the
    source layout's instruction bound, regardless of its conditional choices. -/
theorem Control.completes (c : Control p) (pc : α → Nat) (step : α → Except String (Sum (Bool × β) α))
    (agrees : c.Agrees pc step) (entry : pc start = 0) :
    ∃ result, execute step c.order.order.size start = some (true,result) := by
  suffices run : ∀ fuel s, c.choices[pc s]?.join.isSome = true →
      c.order.order.size ≤ c.order.position (pc s) + fuel →
      ∃ result, execute step fuel s = some (true,result) from
    run _ _ (entry ▸ c.entry) (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro s live enough
    obtain ⟨_,_,inside,_⟩ := c.edges_at live
    omega
  | succ n ih =>
    intro s live enough
    obtain ⟨edges,chosen,_,valid⟩ := c.edges_at live
    have agreed := agrees s edges chosen
    cases out : step s with
    | error e => simp [out] at agreed
    | ok r =>
      cases r with
      | inl r =>
        obtain ⟨ok,value⟩ := r
        simp [out] at agreed
        rw [agreed.1] at chosen
        have halt := Choice.returns chosen
        rw [agreed.2] at halt
        have okTrue : ok = true := by simpa using halt
        exact ⟨value,by simp [execute,out,okTrue]⟩
      | inr next =>
        have selected : pc next ∈ edges := by simpa [out] using agreed
        obtain ⟨alive,higher⟩ := valid _ selected
        simpa [execute,out] using ih next alive (by omega)

end Vive.Core.Loops.AccessSummary
