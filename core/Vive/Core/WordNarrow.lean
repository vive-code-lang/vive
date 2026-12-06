import Vive.Core.RangeReference
import Vive.Core.ReferenceHistory
import Vive.Core.WordNarrow.Shift

/-! Keep a word in the native 32-bit datapath when every write preserves its
    upper zero bits. Loops use the same invariant on every incoming edge. -/
namespace Vive.Core.WordNarrow
open Reference

abbrev Fits (x : UInt64) := x.toNat < 2^32

/-- The C emitter uses the reduced literal count directly. Both word sizes
    therefore shift by exactly the same number, including counts above 63. -/
theorem shift_eq (fit : Fits x) (count : k.toNat % 64 < 32) :
    (.shr : Bin).eval x k = (x.toUInt32 >>> (k.toNat % 64).toUInt32).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [IR.Bin.eval, UInt64.toNat_shiftRight, UInt32.toNat_shiftRight,
        Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt count]

theorem shift_zero (fit : Fits v) (high : 32 ≤ k.toNat % 64) : (.shr : Bin).eval v k = 0 := by
  apply UInt64.toNat_inj.mp
  simp only [IR.Bin.eval,UInt64.toNat_shiftRight,UInt64.toNat_mod,UInt64.reduceToNat,Nat.mod_mod,Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) high))

private theorem high_fits (x k : UInt64) (high : 32 ≤ k.toNat % 64) : Fits ((.shr : Bin).eval x k) := by
  simp only [Fits,IR.Bin.eval,UInt64.toNat_shiftRight,UInt64.toNat_mod,UInt64.reduceToNat,Nat.mod_mod,Nat.shiftRight_eq_div_pow]
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
  apply Nat.lt_of_lt_of_le (UInt64.toNat_lt x)
  calc
    2^64 = 2^32 * 2^32 := by decide
    _ ≤ 2^32 * 2^(k.toNat % 64) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) high)

private def highCount : Arg → Bool
  | .lit k => 32 ≤ k.toNat % 64
  | .reg _ => false

private def arg (narrow : List Nat) : Arg → Bool
  | .lit v => decide (Fits v)
  | .reg i => narrow.contains i

private def bin (narrow : List Nat) (op : Bin) (a b : Arg) : Bool := match op with
  | .band => arg narrow a || arg narrow b
  | .xor | .bor => arg narrow a && arg narrow b
  | .shr => arg narrow a || highCount b
  | .order => true
  | _ => false

/-- One slot's value may be vacant or a different type. Only observable
    words need an upper bound. -/
private def At (s : Slots) (i : Nat) := ∀ v, s[i]? = some (some (.word v)) → Fits v
private def Holds (s : Slots) (narrow : List Nat) := ∀ i ∈ narrow, At s i

private theorem arg_fits (h : Holds s narrow) (known : arg narrow a = true)
    (read : readArg s a = .ok v) : Fits v := by
  cases a with
  | lit x => change Except.ok x = _ at read; cases read; exact of_decide_eq_true known
  | reg i =>
    have mark : i ∈ narrow := List.contains_iff_mem.mp known
    cases found : s[i]? with
    | none => simp [readArg,liveAt,found,bind,Except.bind] at read
    | some value =>
      cases value with
      | none => simp [readArg,liveAt,found,bind,Except.bind] at read
      | some value =>
        cases value <;> simp [readArg,liveAt,found,bind,Except.bind,pure,Except.pure,throw] at read
        subst v
        exact h i mark _ found

private theorem bin_fits (h : Holds s narrow) (known : bin narrow op a b = true)
    (ra : readArg s a = .ok x) (rb : readArg s b = .ok y) : Fits (op.eval x y) := by
  cases op <;> simp [bin] at known
  case band =>
    change (x &&& y).toNat < 2^32
    rw [UInt64.toNat_and]
    rcases known with left|right
    · rw [Nat.and_comm]
      exact Nat.and_lt_two_pow _ (arg_fits h left ra)
    · exact Nat.and_lt_two_pow _ (arg_fits h right rb)
  case xor =>
    change (x ^^^ y).toNat < 2^32
    rw [UInt64.toNat_xor]
    exact Nat.xor_lt_two_pow (arg_fits h known.1 ra) (arg_fits h known.2 rb)
  case bor =>
    change (x ||| y).toNat < 2^32
    rw [UInt64.toNat_or]
    exact Nat.or_lt_two_pow (arg_fits h known.1 ra) (arg_fits h known.2 rb)
  case shr =>
    rcases known with left|right
    · change (x >>> (y % 64)).toNat < 2^32
      rw [UInt64.toNat_shiftRight]
      exact Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (arg_fits h left ra)
    · cases b with
      | lit k => change Except.ok k = _ at rb; cases rb; exact high_fits _ _ (of_decide_eq_true right)
      | reg => contradiction
  case order =>
    simp only [IR.Bin.eval]
    split <;> first | decide | (split <;> decide)

private theorem set_preserves (keep : At s i) (assign : i = d → Fits v) :
    At (s.set! d (some (.word v))) i := by
  intro w read
  by_cases same : d = i
  · subst i
    by_cases hd : d < s.size
    · simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hd] at read
      cases read
      exact assign rfl
    · simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,hd] at read
  · rw [Range.set_other d _ i (by simpa using Ne.symm same)] at read
    exact keep w read


private def smallScalar : ScalarInstr → Bool
  | .bits .binary32 _ => true
  | _ => false

private theorem scalar_fits (small : smallScalar op = true)
    (produced : scalarResult s op = .ok (some v)) : ∃ w, v = .word w ∧ Fits w := by
  cases op <;> try contradiction
  case bits precision src =>
    cases precision <;> try contradiction
    obtain ⟨bits,_,done⟩ := Result.bind_ok produced
    cases done
    refine ⟨_,rfl,?_⟩
    change bits.toNat % 2^64 < 2^32
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) bits.isLt

private def keeps (narrow : List Nat) (callee : String → Bool) (i : Nat) (op : Op) : Bool :=
  match op with
  | .countZeros .. => true
  | .scalar d op => i != d || smallScalar op
  | .set d a => i != d || arg narrow a
  | .bin f d a b => i != d || bin narrow f a b
  | .select _ d _ _ a b => i != d || (arg narrow a && arg narrow b)
  | .lookup d t => i != d || t.words.all (fun w => decide (Fits w))
  | .byteLoad d _ _ layout => i != d || decide (layout.bytes ≤ 4)
  | .byteStore .. => true
  | .call name _ actual windows =>
    !actual.contains i || (actual == [i] && windows.isEmpty && callee name)
  | _ => Range.preservesSlot i op

private def allowed (proc : CheckedProc) (narrow : List Nat) (callee : String → Bool) (i : Nat) :=
  proc.code.all fun
    | .step op .. => keeps narrow callee i op
    | _ => true

private theorem at_pc {proc : CheckedProc} {pc yes no : Nat} (closed : allowed proc narrow f i = true)
    (atPC : proc.code[pc]? = some (.step op yes no)) : keeps narrow f i op = true := by
  obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atPC
  simpa [same] using Array.all_eq_true.mp closed pc bound

private theorem unchanged (raw : runOp policy s m op = .ok out) (known : Range.preservesSlot i op = true)
    (old : At s i) : At out.slots i := by
  obtain ⟨changed,found,away⟩ := Range.preservesSlot_on_edge known out.ok
  intro w read
  rw [Range.reference_writes raw found i away] at read
  exact old _ read

private theorem lane_fits (b : UInt8) {n : Nat} (count : n ≤ 24) :
    (b.toNat <<< n) % 2^64 < 2^32 := by
  apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
  rw [Nat.shiftLeft_eq]
  calc
    b.toNat * 2^n ≤ b.toNat * 2^24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) count)
    _ < 256 * 2^24 := Nat.mul_lt_mul_of_pos_right (UInt8.toNat_lt b) (by decide)
    _ = 2^32 := by decide

private theorem byte_nat (b : UInt8) : b.toNat < 2^32 :=
  Nat.lt_trans (UInt8.toNat_lt _) (by decide)

private theorem byte_fits (view : ByteView) (mem : Memory) (i : Nat) (width : layout.bytes ≤ 4) :
    Fits (view.wordAt mem i layout) := by
  cases layout <;> simp [ByteLayout.bytes] at width <;>
    simp [ByteView.wordAt,ByteLayout.bytes,ByteLayout.shiftAt,ByteLayout.bigEndian,
      Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure]
  case u8 => exact byte_nat _
  case u16le => exact Nat.or_lt_two_pow (byte_nat _) (lane_fits _ (by decide))
  case u16be => exact Nat.or_lt_two_pow (lane_fits _ (by decide)) (byte_nat _)
  case u24le =>
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (byte_nat _) (lane_fits _ (by decide))) (lane_fits _ (by decide))
  case u24be =>
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (lane_fits _ (by decide)) (lane_fits _ (by decide))) (byte_nat _)
  case u32le =>
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (byte_nat _) (lane_fits _ (by decide)))
      (lane_fits _ (by decide))) (lane_fits _ (by decide))
  case u32be =>
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (lane_fits _ (by decide)) (lane_fits _ (by decide)))
      (lane_fits _ (by decide))) (byte_nat _)

private theorem op_preserves (h : Holds s narrow) (mark : i ∈ narrow)
    (known : keeps narrow f i op = true) (raw : runOp policy s m op = .ok out) : At out.slots i := by
  have old := h i mark
  cases op <;> try exact unchanged raw known old
  case countZeros side d a =>
    obtain ⟨v,_,done⟩ := Result.bind_ok raw
    cases done
    apply set_preserves old
    intro _
    exact Nat.lt_of_le_of_lt (side.count_le v) (by decide)
  case scalar d op =>
    obtain ⟨value,produced,done⟩ := Result.bind_ok raw
    cases value with
    | none => cases done; exact old
    | some v =>
      cases done
      by_cases same : i = d
      · subst i
        obtain ⟨w,rfl,fit⟩ := scalar_fits (by simpa [keeps] using known) produced
        exact set_preserves old fun _ => fit
      · intro w read
        rw [Range.set_other d _ i (by simpa using same)] at read
        exact old w read
  case set d a =>
    obtain ⟨v,read,done⟩ := Result.bind_ok raw
    cases done
    apply set_preserves old
    rintro rfl
    exact arg_fits h (by simpa [keeps] using known) read
  case bin op d a b =>
    obtain ⟨v,ra,next⟩ := Result.bind_ok raw
    obtain ⟨w,rb,done⟩ := Result.bind_ok next
    cases done
    apply set_preserves old
    rintro rfl
    exact bin_fits h (by simpa [keeps] using known) ra rb
  case select cmp d a b yes no =>
    obtain ⟨x,_,next⟩ := Result.bind_ok raw
    obtain ⟨y,_,next⟩ := Result.bind_ok next
    obtain ⟨v,read,done⟩ := Result.bind_ok next
    cases done
    apply set_preserves old
    rintro rfl
    apply arg_fits h _ read
    split <;> simp_all [keeps]
  case lookup d table =>
    obtain ⟨v,_,done⟩ := Result.bind_ok raw
    cases hit : table.words[v.toNat]? <;> simp [hit,pure,Except.pure] at done <;> subst out
    · exact old
    · apply set_preserves old
      rintro rfl
      have all := Array.all_eq_true.mp (by simpa [keeps] using known :
        table.words.all (fun w => decide (Fits w)) = true)
      obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp hit
      exact of_decide_eq_true (by simpa [same] using all v.toNat bound)
  case byteLoad d src a layout =>
    obtain ⟨view,_,next⟩ := Result.bind_ok raw
    obtain ⟨v,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> cases done
    · exact old
    · apply set_preserves old
      rintro rfl
      exact byte_fits view m v.toNat (by simpa [keeps] using known)
  case call => contradiction


/-- A unary helper can pass its range back to the caller when all its writes
    preserve a narrow input. A call that passes that input to another helper
    is deliberately outside this leaf summary. -/
private def leaf (p : Checked) (name : String) :=
  (p.procs.find? (·.decl.name == name)).any fun proc =>
    proc.decl.nativeLeaf.isNone && proc.decl.args.length == 1 &&
      allowed proc [0] (fun _ => false) 0

private theorem singleton_holds (h : At s 0) : Holds s [0] := by
  intro i hi
  simpa only [List.mem_singleton.mp hi] using h

private theorem leaf_history (trace : History p policy proc start pc s)
    (closed : allowed proc [0] (fun _ => false) 0 = true) (input : At start 0) : At s 0 := by
  induction trace with
  | entry => exact input
  | jump _ _ ih => exact ih closed input
  | op _ atPC raw ih =>
    exact op_preserves (singleton_holds (ih closed input)) (by simp) (at_pc closed atPC) raw
  | windowRefused _ _ _ ih => exact ih closed input
  | @call _ _ _ _ _ _ actual _ _ _ _ _ _ _ _ _ prior atPC _ found body ret ih _ =>
    have away : 0 ∉ actual := by simpa [keeps,List.contains_iff_mem] using at_pc closed atPC
    intro w read
    rw [Range.call_other _ _ _ 0 away] at read
    exact ih closed input _ read

private theorem bang_fit (h : At s i) (read : s[i]! = some (.word w)) : Fits w := by
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at read
  cases found : s[i]? with
  | none => simp [found] at read
  | some val =>
    simp [found] at read
    subst val
    exact h _ found

private theorem enter_single (h : At s i) : At (entrySlots proc #[s[i]!]) 0 := by
  intro w read
  rw [entrySlots,Array.getElem?_append_left (by simp)] at read
  exact bang_fit h (by simpa using read)

private theorem restore_single (h : At returned 0) :
    At (restoreArgs (moveArgs s [i]) [i] returned) i := by
  intro w read
  change ((s.set! i none).set! i returned[0]!)[i]? = some (some (.word w)) at read
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self] at read
  split at read <;> simp at read
  exact bang_fit h read

private theorem history (trace : History p policy proc start pc s)
    (closed : ∀ i ∈ narrow, allowed proc narrow (leaf p) i = true)
    (input : Holds start narrow) : Holds s narrow := by
  induction trace with
  | entry => exact input
  | jump _ _ ih => exact ih closed input
  | op _ atPC raw ih =>
    exact fun i mark => op_preserves (ih closed input) mark (at_pc (closed i mark) atPC) raw
  | windowRefused _ _ _ ih => exact ih closed input
  | @call _ _ _ _ name _ actual windows _ _ _ _ _ _ _ _ prior atPC prepared found body ret ih _ =>
    have priorH := ih closed input
    intro i mark
    have ok := at_pc (closed i mark) atPC
    by_cases away : i ∉ actual
    · intro w read
      rw [Range.call_other _ _ _ i away] at read
      exact priorH i mark w read
    · obtain ⟨⟨args,empty⟩,hit⟩ : (actual = [i] ∧ windows = []) ∧ leaf p name = true := by
        simpa [keeps,List.contains_iff_mem,away] using ok
      subst actual; subst windows
      simp only [prepare_empty,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at prepared
      obtain ⟨rfl,rfl⟩ := prepared
      simp [leaf,found] at hit
      apply restore_single
      apply leaf_history body hit.2
      simpa using enter_single (proc := _) (priorH i mark)

private structure Plan (callee : String → Bool) (proc : CheckedProc) where
  slots : List Nat
  localSlot : ∀ i ∈ slots, proc.decl.args.length ≤ i
  closed : ∀ i ∈ slots, allowed proc slots callee i = true

private def empty (callee : String → Bool) (proc : CheckedProc) : Plan callee proc :=
  ⟨[],by simp,by simp⟩

private theorem not_written (known : Range.writtenSlots true op = some dsts) (away : i ∉ dsts) :
    keeps narrow f i op = true := by
  have preserved : Range.preservesSlot i op = true := by
    simp [Range.preservesSlot,known,away]
  have single {d : Nat} (h : (![d].contains i) = true) : (i != d) = true := by
    simpa [List.contains_iff_mem] using h
  unfold keeps
  split <;> first
    | rfl
    | exact preserved
    | exact Bool.or_eq_true_iff.mpr (.inl preserved)
    | exact Bool.or_eq_true_iff.mpr (.inl (single preserved))

private def inputs : Op → List Nat
  | .set _ a => regs [a]
  | .bin _ _ a b | .select _ _ _ _ a b => regs [a,b]
  | _ => []
where
  regs (args : List Arg) := args.filterMap fun | .reg i => some i | .lit _ => none

private structure Uses where
  definitions : Array (List Op)
  users : Array (List Nat)
  edges : Nat := 0

private def index (proc : CheckedProc) : Option Uses := do
  let n := proc.decl.slots.length
  let mut uses := { definitions := Array.replicate n [], users := Array.replicate n [] : Uses }
  for ins in proc.code do
    if let .step op .. := ins then
      let dsts ← Range.writtenSlots true op
      for d in dsts do
        uses := { uses with definitions := uses.definitions.modify d (op :: ·) }
        for src in inputs op do
          uses := { uses with users := uses.users.modify src (d :: ·), edges := uses.edges + 1 }
  return uses

/-- Each removed slot can enqueue its users once. The initial queue plus the
    number of use edges bounds the complete traversal. -/
private def removeWide (g : Uses) (callee : String → Bool) : Nat → List Nat → List Nat → List Nat
  | _, [], live => live
  | 0, _ :: _, _ => []
  | fuel+1, i :: todo, live =>
    if !live.contains i || (g.definitions[i]?.getD []).all (keeps live callee i) then
      removeWide g callee fuel todo live
    else removeWide g callee fuel (g.users[i]?.getD [] ++ todo) (live.erase i)

private theorem remaining (g : Uses) (f : String → Bool) (fuel : Nat) (todo live : List Nat) :
    removeWide g f fuel todo live ⊆ live := by
  induction fuel generalizing todo live with
  | zero => cases todo <;> simp [removeWide]
  | succ fuel ih =>
    cases todo with
    | nil => simp [removeWide]
    | cons i rest =>
      simp only [removeWide]
      split
      · exact ih _ _
      · exact List.Subset.trans (ih _ _) List.erase_subset

private def validates (slots : List Nat) (f : String → Bool) (op : Op) :=
  (Range.writtenSlots true op).any fun dsts => dsts.all fun i => !slots.contains i || keeps slots f i op

private theorem validated (valid : validates slots f op = true) (mark : i ∈ slots) :
    keeps slots f i op = true := by
  cases known : Range.writtenSlots true op with
  | none => simp [validates,known] at valid
  | some dsts =>
    by_cases mem : i ∈ dsts
    · have all : dsts.all (fun j => !slots.contains j || keeps slots f j op) = true := by
        simpa [validates,known] using valid
      simpa [List.contains_iff_mem,mark] using List.all_eq_true.mp all i mem
    · exact not_written known mem

private def verify (callee : String → Bool) (proc : CheckedProc) (slots : List Nat)
    (locals : ∀ i ∈ slots, proc.decl.args.length ≤ i) : Plan callee proc :=
  if proof : proc.code.all (fun | .step op .. => validates slots callee op | _ => true) then
    ⟨slots,locals,by
      intro i mark
      apply Array.all_eq_true.mpr
      intro pc bound
      have valid := Array.all_eq_true.mp proof pc bound
      cases ins : proc.code[pc] <;> simp [ins] at valid ⊢
      exact validated valid mark⟩
  else empty callee proc

private def analyze (callee : String → Bool) (proc : CheckedProc) : Plan callee proc := Id.run do
  let some g := index proc | return empty callee proc
  let locals := proc.decl.locals.zipIdx.filterMap fun (s,j) =>
    if s.ty == .word then some (proc.decl.args.length + j) else none
  let slots := removeWide g callee (locals.length + g.edges) locals locals
  if slots.isEmpty then return empty callee proc
  return verify callee proc slots (by
    intro i hi
    obtain ⟨⟨s,j⟩,_,picked⟩ := List.mem_filterMap.mp (remaining _ _ _ _ _ hi)
    change (if s.ty == .word then some (proc.decl.args.length + j) else none) = some i at picked
    split at picked <;> simp_all <;> omega)

private def plan (p : Checked) (proc : CheckedProc) : Plan (leaf p) proc :=
  if proc.code.any (fun
    | .step (.bin .shr _ (.reg _) (.lit _)) .. => true
    | _ => false) then analyze (leaf p) proc else empty (leaf p) proc

def select (p : Checked) (proc : CheckedProc) := (plan p proc).slots

/-- On every reachable interpreter prefix, the selected C expression has the
    exact Core word value. Every emitted 32-bit shift has a defined count. -/
theorem reference_shift (reach : Reachable p policy root args initial proc pc s)
    (rootMember : root ∈ p.procs) (rootShape : args.size = root.decl.args.length)
    (arity : incomingArity p proc = true) (read : readArg s (.reg i) = .ok v)
    (hit : shift? (select p proc) i k = some rule) :
    match rule with
    | .word32 n => n < 32 ∧ (.shr : Bin).eval v k = (v.toUInt32 >>> n.toUInt32).toUInt64
    | .zero => (.shr : Bin).eval v k = 0 := by
  unfold shift? at hit
  split at hit <;> try contradiction
  rename_i mark
  have selected : i ∈ (plan p proc).slots := List.contains_iff_mem.mp mark
  obtain ⟨argv,shape,trace⟩ := reach.entry_history rootMember rootShape arity
  have start : Holds (entrySlots proc argv) (plan p proc).slots := by
    intro j hj w seen
    have localSlot := (plan p proc).localSlot j hj
    exact False.elim (entry_local_not_word proc argv j (by omega) w seen)
  have fit := arg_fits (history trace (plan p proc).closed start)
    (by simpa [arg,List.contains_iff_mem] using selected : arg (plan p proc).slots (.reg i) = true) read
  dsimp only at hit
  split at hit <;> rename_i count <;> cases Option.some.inj hit
  · exact ⟨count,shift_eq fit count⟩
  · exact shift_zero fit (by omega)

/-- A closed set of locals whose word values fit the 32-bit datapath.
    This analysis uses the procedure alone, so external replies can
    supply arbitrary values to their listed arguments. -/
abbrev Locals (proc : CheckedProc) := Plan (fun _ => false) proc

def locals (proc : CheckedProc) : Locals proc := analyze (fun _ => false) proc

def Locals.upper? (c : Locals proc) : Arg → Option Nat
  | .lit n => some n.toNat
  | .reg i => if i ∈ c.slots then some (2^32-1) else none

def Frame (proc : CheckedProc) (slots : Slots) := ∀ c : Locals proc, Holds slots c.slots

theorem Frame.entry (arity : args.size = proc.decl.args.length) : Frame proc (entrySlots proc args) := by
  intro c j mark w seen
  have localSlot := c.localSlot j mark
  exact False.elim (entry_local_not_word proc args j (by omega) w seen)

theorem Frame.read {a : Arg} (h : Frame proc slots) (plan : Locals proc) (cap : plan.upper? a = some bound)
    (seen : readArg slots a = .ok w) : w.toNat ≤ bound := by
  cases a with
  | lit n => cases seen; cases cap; exact Nat.le_refl _
  | reg i =>
    change (if i ∈ plan.slots then some (2^32-1) else none) = some bound at cap
    split at cap <;> try contradiction
    rename_i marked
    have fit := arg_fits (h plan) (by simpa [arg] using marked) seen
    unfold Fits at fit
    cases cap
    omega

theorem Frame.op {pc : Nat} {op : Op} (h : Frame proc slots) (site : proc.code[pc]? = some (.step op yes no))
    (ran : runOp policy slots m op = .ok out) : Frame proc out.slots :=
  fun c i mark => op_preserves (h c) mark (at_pc (c.closed i mark) site) ran

theorem Frame.float (h : Frame proc slots) {d : Nat} : Frame proc (slots.set! d (some (.fp p bits))) := by
  intro c i mark w seen
  by_cases eq : d = i
  · subst d
    have inside : i < slots.size := by simpa using (Array.getElem?_eq_some_iff.mp seen).1
    simp [inside] at seen
  · exact h c i mark w (by simpa [eq] using seen)

theorem Frame.call {pc : Nat} (h : Frame proc slots) (site : proc.code[pc]? = some (.step (.call name types args ws) yes no))
    (untouched : ∀ i, i ∉ args → out[i]? = slots[i]?) : Frame proc out := by
  intro c i mark w seen
  have condition := at_pc (c.closed i mark) site
  have away : i ∉ args := by simpa [keeps] using condition
  exact h c i mark w ((untouched i away).symm.trans seen)

end Vive.Core.WordNarrow
