import Vive.Core.RangeReference
import Vive.Core.LowWordPlan
import Vive.Core.ReferenceHistory
import Vive.Core.StoredWordPlan
import Vive.Core.Reference.SlotTransfer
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

private def arg (narrow : Nat → Bool) : Arg → Bool
  | .lit v => decide (Fits v)
  | .reg i => narrow i

private def bin (narrow : Nat → Bool) (op : Bin) (a b : Arg) : Bool := match op with
  | .shr => arg narrow a || highCount b
  | .order => true
  | _ => LowWord.bitwise32 (arg narrow) op a b

/-- One slot's value may be vacant or a different type. Only observable
    words need an upper bound. -/
private def At (s : Slots) (i : Nat) := ∀ v, s[i]? = some (some (.word v)) → Fits v
private def Holds (s : Slots) (narrow : List Nat) := ∀ i ∈ narrow, At s i

private theorem arg_fits (h : Holds s narrow) (known : arg narrow.contains a = true)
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

private theorem bin_fits (h : Holds s narrow) (known : bin narrow.contains op a b = true)
    (ra : readArg s a = .ok x) (rb : readArg s b = .ok y) : Fits (op.eval x y) := by
  by_cases bitwise : LowWord.bitwise32 (arg narrow.contains) op a b
  · exact (LowWord.bitwise32_fits bitwise (fun hx => arg_fits h hx ra) (fun hy => arg_fits h hy rb)).2
  cases op <;> simp [bin,bitwise] at known
  · rcases known with left|right
    · change (x >>> (y % 64)).toNat < 2^32
      rw [UInt64.toNat_shiftRight]
      exact Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (arg_fits h left ra)
    · cases b with
      | lit k => change Except.ok k = _ at rb; cases rb; exact high_fits _ _ (of_decide_eq_true right)
      | reg => contradiction
  · simp only [IR.Bin.eval]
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

private abbrev Callees := String → Option (Array Bool)
private def unknown : Callees := fun _ => none

/-- Only the analysis sees the reduced set of writes. A repeated actual
    remains in the list if any of its positions lacks a guarantee. -/
private def losses (args : List Nat) (safe : Array Bool) :=
  args.zipIdx.filterMap fun (i,j) => if safe[j]?.getD false then none else some i

private def writes (f : Callees) (op : Op) : Op :=
  match op with
  | .call name types args [] =>
    match f name with
    | some safe => if safe.size == args.length then .call name types (losses args safe) [] else op
    | none => op
  | _ => op

@[simp] private theorem unknown_writes (op : Op) : writes unknown op = op := by
  unfold writes
  split <;> rfl

private theorem ordinary_writes (raw : runOp policy s m op = .ok out) : writes f op = op := by
  unfold writes
  split <;> first | rfl | contradiction

private def keeps (narrow : Nat → Bool) (i : Nat) (op : Op) : Bool :=
  match op with
  | .countZeros .. | .clear _ => true
  | .scalar d op => i != d || smallScalar op
  | .set d a => i != d || arg narrow a
  | .bin f d a b => i != d || bin narrow f a b
  | .select _ d _ _ a b => i != d || (arg narrow a && arg narrow b)
  | .lookup d t => i != d || t.words.all (fun w => decide (Fits w))
  | .byteLoad d _ _ layout => i != d || decide (layout.bytes ≤ 4)
  | .byteStore .. => true
  | .call _ _ actual _ => !actual.contains i
  | _ => Range.preservesSlot i op

/-- At indexed writes a call already lists this slot among its losses. -/
private def keepsWrite (slots : Nat → Bool) (i : Nat) (op : Op) :=
  match op with
  | .call .. => false
  | _ => keeps slots i op

private def allowed (proc : CheckedProc) (narrow : List Nat) (callee : Callees) (i : Nat) :=
  proc.code.all fun
    | .step op .. => keeps narrow.contains i (writes callee op)
    | _ => true

private theorem at_pc {proc : CheckedProc} {pc yes no : Nat} (closed : allowed proc narrow f i = true)
    (atPC : proc.code[pc]? = some (.step op yes no)) : keeps narrow.contains i (writes f op) = true := by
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
    (known : keeps narrow.contains i op = true) (raw : runOp policy s m op = .ok out) : At out.slots i := by
  have old := h i mark
  cases op <;> try exact unchanged raw known old
  case clear d =>
    cases raw
    intro w read
    by_cases same : d = i
    · subst d
      have inside : i < s.size := by simpa using (Array.getElem?_eq_some_iff.mp read).1
      simp [inside] at read
    · exact old w (by simpa [same] using read)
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

@[inline] private def live (mask : Array Bool) (slot : Nat) := mask[slot]?.getD false

private structure Plan (callee : Callees) (proc : CheckedProc) where
  selected : Selection
  localSlot : ∀ i ∈ selected.toList, proc.decl.args.length ≤ i
  closed : ∀ i ∈ selected.toList, allowed proc selected.toList callee i = true

private def Plan.slots (p : Plan callee proc) := p.selected.toList

private def empty (callee : Callees) (proc : CheckedProc) : Plan callee proc :=
  ⟨{},by simp [Selection.toList],by simp [Selection.toList]⟩

private theorem not_written (known : Range.writtenSlots true op = some dsts) (away : i ∉ dsts) :
    keeps narrow i op = true := by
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
  users : Array (List (Nat × Op))
  edges : Nat := 0

private def index (proc : CheckedProc) (callee : Callees) : Option Uses := do
  let n := proc.decl.slots.length
  let mut uses := { definitions := Array.replicate n [], users := Array.replicate n [] : Uses }
  for ins in proc.code do
    if let .step op .. := ins then
      let op := writes callee op
      let dsts ← Range.writtenSlots true op
      for d in dsts do
        uses := { uses with definitions := uses.definitions.modify d (op :: ·) }
        for src in inputs op do
          uses := { uses with users := uses.users.modify src ((d,op) :: ·), edges := uses.edges + 1 }
  return uses

/-- Each slot loses its bound at most once. Revisit only the writes that
    read it, even when many unrelated writes share their destination. -/
private def removeWide (g : Uses) : Nat → List Nat → Array Bool → Array Bool
  | _, [], mask => mask
  | 0, _ :: _, _ => #[]
  | fuel+1, i :: todo, mask =>
    if !live mask i then removeWide g fuel todo mask else
      let mask := mask.set! i false
      let next := (g.users[i]?.getD []).foldl (fun pending (dst,op) =>
        if live mask dst && !keepsWrite (live mask) dst op then dst :: pending else pending) todo
      removeWide g fuel next mask

private def validates (slots : Nat → Nat → Bool) (marked : Nat → Bool) (op : Op) :=
  (Range.writtenSlots true op).any fun dsts => dsts.all fun i => !marked i || keeps (slots i) i op

private theorem validated (valid : validates slots marked op = true) (mark : marked i = true) :
    keeps (slots i) i op = true := by
  cases known : Range.writtenSlots true op with
  | none => simp [validates,known] at valid
  | some dsts =>
    by_cases mem : i ∈ dsts
    · have all : dsts.all (fun j => !marked j || keeps (slots j) j op) = true := by
        simpa [validates,known] using valid
      simpa [List.contains_iff_mem,mark] using List.all_eq_true.mp all i mem
    · exact not_written known mem

private def verify (callee : Callees) (proc : CheckedProc) (mask : Array Bool) : Plan callee proc :=
  let selected : Selection := ⟨proc.decl.args.length, mask⟩
  let mark := selected.contains
  if proof : proc.code.all (fun | .step op .. => validates (fun _ => mark) mark (writes callee op) | _ => true) then
    ⟨selected,by
      intro i mem
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1,by
      intro i mem
      apply Array.all_eq_true.mpr
      intro pc bound
      have valid := Array.all_eq_true.mp proof pc bound
      cases ins : proc.code[pc] <;> simp [ins,mark,← Selection.members_live] at valid ⊢
      exact validated valid (List.contains_iff_mem.mpr mem)⟩
  else empty callee proc

private def analyzeUses (callee : Callees) (proc : CheckedProc) (g : Uses) : Plan callee proc := Id.run do
  let first := proc.decl.args.length
  let mut mask := Array.replicate first false
  for s in proc.decl.locals do mask := mask.push (s.ty == .word)
  let mut wide := []
  for i in [first:mask.size] do
    if live mask i && !(g.definitions[i]?.getD []).all (keepsWrite (live mask) i) then
      wide := i :: wide
  mask := removeWide g (mask.size + g.edges) wide mask
  if mask.contains true then return verify callee proc mask
  return empty callee proc

private def analyze (callee : Callees) (proc : CheckedProc) :=
  match index proc callee with
  | none => empty callee proc
  | some g => analyzeUses callee proc g

private def Preserves (callee : Callees) (proc : CheckedProc) (safe : Array Bool) : Prop :=
  safe.size = proc.decl.args.length ∧ ∃ c : Plan callee proc,
    ∀ j, safe[j]? = some true → allowed proc (j :: c.slots) callee j = true

/-- No formal bounds are assumed for the local analysis. Each candidate
    may additionally rely on its own incoming value being narrow. -/
private def arguments (callee : Callees) (proc : CheckedProc) : Option {safe // Preserves callee proc safe} := do
  guard (proc.decl.nativeLeaf.isNone && !proc.code.isEmpty)
  let g ← index proc callee
  let c := analyzeUses callee proc g
  let candidate := fun j i => decide (i = j) || c.selected.contains i
  let safe := Array.ofFn fun j : Fin proc.decl.args.length =>
    (g.definitions[j.val]?.getD []).all (keepsWrite (candidate j.val) j.val)
  if ok : proc.code.all (fun
      | .step op .. => validates candidate (fun j => safe[j]?.getD false) (writes callee op)
      | _ => true) then
    return ⟨safe,by
      refine ⟨by simp [safe],c,?_⟩
      intro j mark
      apply Array.all_eq_true.mpr
      intro pc bound
      have valid := Array.all_eq_true.mp ok pc bound
      cases ins : proc.code[pc] <;> simp [ins] at valid ⊢
      have same : (j :: c.slots).contains = candidate j := by
        funext i
        simp [candidate,Plan.slots,← Selection.members_live]
      rw [same]
      exact validated valid (by simp [mark])⟩
  else none

private abbrev Table := Std.HashMap String (Thunk (Option (Array Bool)))

abbrev Summaries := Thunk Table

private def Table.lookup (table : Table) : Callees :=
  fun name => table[name]?.bind (·.get)

private def summary (calls : Callees) (q : CheckedProc) :=
  (arguments calls q).map Subtype.val

private def dependencies (table : Table) (calls : List (String × List Ty)) : Table :=
  calls.foldr (fun call kept => match table[call.1]? with
    | some row => kept.insert call.1 row
    | none => kept) {}

private def addSummary (defs : Std.HashMap String CheckedProc) (q : CheckedProc) (later : Table) :=
  let name := q.decl.name
  let deps := dependencies later (q.graph.flow.get.toOption.map (·.calls) |>.getD [])
  later.insert name (Thunk.mk fun _ => defs[name]?.bind (summary deps.lookup))

/-- Each worker is analyzed on demand. Its thunk retains only the already
    indexed callees from its own call list. Back edges carry no bounds.
    The declaration index preserves first-match lookup. -/
def summaries (p : Checked) : Summaries := Thunk.mk fun _ =>
  p.procs.foldr (addSummary p.proceduresByName) {}

private def Summaries.lookup (index : Summaries) : Callees := index.get.lookup

private def Stable (p : Checked) (q : CheckedProc) (safe : Array Bool) : Prop :=
  safe.size = q.decl.args.length ∧
  ∀ {policy argv pc slots j}, History p policy q (entrySlots q argv) pc slots →
    argv.size = q.decl.args.length → safe[j]? = some true →
    At (entrySlots q argv) j → At slots j

/-- A summary for a name describes every reachable prefix of its declared worker. -/
private def Sound (p : Checked) (f : Callees) :=
  ∀ {name q safe}, p.procs.find? (·.decl.name == name) = some q → f name = some safe → Stable p q safe

/-- A formal may rely on itself and the locals. Each local uses only the locals. -/
private def Closed (proc : CheckedProc) (f : Callees) (narrow : List Nat) :=
  ∀ i ∈ narrow, ∃ inputs, i ∈ inputs ∧ inputs ⊆ narrow ∧ allowed proc inputs f i = true

private theorem history (trace : History p policy proc start pc s)
    (sound : Sound p f) (closed : Closed proc f narrow)
    (input : Holds start narrow) : Holds s narrow := by
  induction trace with
  | entry => exact input
  | jump _ _ ih => exact ih closed input
  | op _ atPC raw ih =>
    intro i mark
    obtain ⟨_,here,within,allowed⟩ := closed i mark
    exact op_preserves (fun k m => ih closed input k (within m)) here
      (by simpa only [ordinary_writes raw] using at_pc allowed atPC) raw
  | windowRefused _ _ _ ih => exact ih closed input
  | @call outer _ _ slots name _ actual windows _ _ _ _ q _ returned _ prior atPC prepared found body ret ih _ =>
    have priorH := ih closed input
    intro i mark w read
    obtain ⟨_,_,_,allowed⟩ := closed i mark
    have ok := at_pc allowed atPC
    by_cases passed : i ∉ actual
    · rw [Range.call_other _ _ _ i passed] at read
      exact priorH i mark w read
    have passed := Classical.not_not.mp passed
    cases windows with
    | cons hd tl => simp [writes,keeps,passed] at ok
    | nil =>
      simp only [SlotTransfer.prepare,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at prepared
      obtain ⟨rfl,rfl⟩ := prepared
      simp only [writes] at ok
      cases result : f name with
      | none => simp [result,keeps,passed] at ok
      | some safe =>
        by_cases unequal : safe.size ≠ actual.length
        · simp [result,unequal,keeps,passed] at ok
        have arity := Classical.not_not.mp unequal
        have miss : i ∉ losses actual safe := by simpa [result,arity,keeps] using ok
        obtain ⟨size,stable⟩ := sound found result
        have inside : i < slots.size := by
          simpa [restoreArgs_size,moveArgs_size] using (Array.getElem?_eq_some_iff.mp read).1
        obtain ⟨j,pos,restored⟩ := SlotTransfer.received (out := returned) passed inside
        have valid : j < actual.length := (List.getElem?_eq_some_iff.mp pos).1
        have marked : safe[j]? = some true := by
          have inRange : j < safe.size := by omega
          rw [getElem?_pos safe j inRange]
          by_cases h : safe[j] = true
          · rw [h]
          exfalso
          apply miss
          exact List.mem_filterMap.mpr ⟨(i,j),List.mem_zipIdx_iff_getElem?.mpr pos,by simp [inRange,h]⟩
        have room : j < returned.size := by
          rw [body.frame_size]
          simp [entrySlots]
          omega
        have initial : At (entrySlots q (SlotTransfer.actuals slots actual)) j := by
          intro v seen
          rw [SlotTransfer.entered_slot pos inside] at seen
          exact priorH i mark _ seen
        change (SlotTransfer.restored slots actual returned)[i]? = _ at read
        rw [restored room] at read
        exact stable body (by simp; omega) marked initial w read

private theorem summary_sound (h : Sound p f) (result : summary f q = some safe) : Stable p q safe := by
  unfold summary at result
  obtain ⟨cert,_,rfl⟩ := Option.map_eq_some'.mp result
  obtain ⟨size,c,ok⟩ := cert.property
  refine ⟨size,?_⟩
  intro policy argv pc slots j trace arity mark incoming
  have closed : Closed q f (j :: c.slots) := by
    intro i hit
    rcases List.mem_cons.mp hit with rfl | m
    · exact ⟨_,hit,fun _ e => e,ok _ mark⟩
    · exact ⟨c.slots,m,fun _ e => List.mem_cons_of_mem _ e,c.closed i m⟩
  have initial : Holds (entrySlots q argv) (j :: c.slots) := by
    intro i hit
    rcases List.mem_cons.mp hit with rfl | m
    · exact incoming
    · have loc := c.localSlot i m
      exact fun _ seen => False.elim (entry_local_not_word q _ i (by omega) _ seen)
  exact history trace h closed initial j (by simp)

private theorem dependencies_sound {table : Table} (h : Sound p table.lookup) (calls) :
    Sound p (dependencies table calls).lookup := by
  intro name proc safe found got
  apply h found
  induction calls with
  | nil => simp [dependencies,Table.lookup] at got
  | cons call calls ih =>
    cases row : table[call.1]? with
    | none => apply ih; simpa [dependencies,row] using got
    | some v =>
      by_cases same : call.1 = name
      · subst name; simpa [Table.lookup,dependencies,row,Std.HashMap.getElem?_insert] using got
      · apply ih; simpa [Table.lookup,dependencies,row,same,Std.HashMap.getElem?_insert] using got

private theorem summaries_sound (p : Checked) : Sound p (summaries p).lookup := by
  change Sound p (p.procs.foldr (addSummary p.proceduresByName) {}).lookup
  generalize p.procs = qs
  induction qs with
  | nil => simp [Sound,Table.lookup]
  | cons q qs ih =>
    intro name proc safe found got
    simp only [List.foldr_cons,addSummary,Table.lookup,Std.HashMap.getElem?_insert] at got
    by_cases same : q.decl.name = name
    · simp [same,Thunk.get,Checked.proceduresByName_eq,found] at got
      exact summary_sound (dependencies_sound ih _) got
    · apply ih found
      simpa [Table.lookup,same] using got

/-- Unsigned extrema and bitwise operations that update one of their operands. -/
def accumulator? : Instr → Option Nat
  | .step (.bin op d (.reg i) (.reg j)) .. =>
    if (op matches .band | .bor | .xor) && (i == d || j == d) then some d else none
  | .step (.select cmp d x y a b) .. =>
    if (x == .reg d || y == .reg d) &&
        (StoredWord.selectsMin cmp x y a b || StoredWord.selectsMin cmp x y b a) then some d else none
  | _ => none

private def plan (f : Callees) (proc : CheckedProc) : Plan f proc :=
  if proc.code.any (fun
    | .step (.bin .shr _ (.reg _) (.lit _)) .. => true
    | .step (.bin .bor ..) .. | .step (.bin .xor ..) .. => true
    | ins => (accumulator? ins).isSome) then analyze f proc else empty f proc

def selectWith (index : Summaries) (proc : CheckedProc) := (plan index.lookup proc).selected

def select (p : Checked) (proc : CheckedProc) := selectWith (summaries p) proc

theorem selected_local (hit : i ∈ select graph proc) : proc.decl.args.length ≤ i :=
  (plan (summaries graph).lookup proc).localSlot i hit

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
  have selected : i ∈ (plan (summaries p).lookup proc).slots := Selection.contains_iff_mem.mp mark
  obtain ⟨argv,shape,trace⟩ := reach.entry_history rootMember rootShape arity
  have start : Holds (entrySlots proc argv) (plan (summaries p).lookup proc).slots := by
    intro j hj w seen
    have localSlot := (plan (summaries p).lookup proc).localSlot j hj
    exact False.elim (entry_local_not_word proc argv j (by omega) w seen)
  have closed : Closed proc (summaries p).lookup (plan (summaries p).lookup proc).slots :=
    fun i m => ⟨_,m,fun _ e => e,(plan (summaries p).lookup proc).closed i m⟩
  have fit := arg_fits (history trace (summaries_sound p) closed start)
    (by simpa [arg,List.contains_iff_mem] using selected : arg (plan (summaries p).lookup proc).slots.contains (.reg i) = true) read
  dsimp only at hit
  split at hit <;> rename_i count <;> cases Option.some.inj hit
  · exact ⟨count,shift_eq fit count⟩
  · exact shift_zero fit (by omega)

/-- A closed set of locals whose word values fit the 32-bit datapath.
    This analysis uses the procedure alone, so external replies can
    supply arbitrary values to their listed arguments. -/
abbrev Locals (proc : CheckedProc) := Plan unknown proc

def locals (proc : CheckedProc) : Locals proc := analyze unknown proc

def Locals.upper? (c : Locals proc) : Arg → Option Nat
  | .lit n => some n.toNat
  | .reg i => if c.selected.contains i then some (2^32-1) else none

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
    change (if plan.selected.contains i then some (2^32-1) else none) = some bound at cap
    split at cap <;> try contradiction
    rename_i marked
    have fit := arg_fits (a := .reg i) (h plan) (List.contains_iff_mem.mpr (Selection.contains_iff_mem.mp marked)) seen
    unfold Fits at fit
    cases cap
    omega

theorem Frame.op {pc : Nat} {op : Op} (h : Frame proc slots) (site : proc.code[pc]? = some (.step op yes no))
    (ran : runOp policy slots m op = .ok out) : Frame proc out.slots :=
  fun c i mark => op_preserves (h c) mark (by simpa using at_pc (c.closed i mark) site) ran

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
