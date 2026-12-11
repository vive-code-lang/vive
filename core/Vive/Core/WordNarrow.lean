-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Fields
import Vive.Core.RangeReference
import Vive.Core.Reference.SlotTransfer
import Vive.Core.WordNarrow.Plan

/-! Bounds for the private words and call arguments selected by the planner
    hold at every reachable instruction of the reference machine. -/
namespace Vive.Core.WordNarrow
open Reference Transfer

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

@[simp] private theorem unknown_writes (op : Op) : writes unknown op = op := by
  unfold writes
  split <;> rfl

private theorem ordinary_writes (raw : runOp policy s m op = .ok out) : writes f op = op := by
  unfold writes
  split <;> first | rfl | contradiction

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

private theorem byte_fits (view : ByteView) (mem : Memory) (i : Nat) (width : layout.bytes ≤ 4) :
    Fits (view.wordAt mem i layout) := by
  have cap : layout.bytes ≤ 4 → layout.maxValue.toNat < 2^32 := by cases layout <;> decide
  exact Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp (CopyBytes.value_fits view mem i layout)) (cap width)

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

private def Stable (p : Checked) (q : CheckedProc) (safe : Array Bool) : Prop :=
  safe.size = q.decl.args.length ∧
  ∀ {policy argv pc slots j}, History p policy q (entrySlots q argv) pc slots →
    argv.size = q.decl.args.length → safe[j]? = some true →
    At (entrySlots q argv) j → At slots j

/-- A formal may rely on itself and the locals. Each local uses only the locals. -/
private def Closed (proc : CheckedProc) (f : Callees) (narrow : List Nat) :=
  ∀ i ∈ narrow, ∃ inputs, i ∈ inputs ∧ inputs ⊆ narrow ∧ allowed proc inputs f i = true

private theorem history (trace : History p policy proc start pc s)
    (sound : Sound p (Stable p) f) (closed : Closed proc f narrow)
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

private theorem summary_sound (h : Sound p (Stable p) f) (checked : Preserves f q safe) : Stable p q safe := by
  obtain ⟨size,c,ok⟩ := checked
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

/-- Every word read from a selected slot fits in 32 bits at any reachable instruction. -/
theorem selected_fit (reach : Reachable p policy root args initial proc pc s)
    (rootMember : root ∈ p.procs) (rootShape : args.size = root.decl.args.length)
    (arity : incomingArity p proc = true) (selected : i ∈ select p proc)
    (read : readArg s (.reg i) = .ok v) : Fits v := by
  obtain ⟨argv,shape,trace⟩ := reach.entry_history rootMember rootShape arity
  have start : Holds (entrySlots proc argv) (select p proc).toList := by
    intro j hj w seen
    have localSlot := selected_local (graph := p) (proc := proc) hj
    exact False.elim (entry_local_not_word proc argv j (by omega) w seen)
  have closed : Closed proc (summaries p).lookup (select p proc).toList :=
    fun i m => ⟨_,m,fun _ e => e,selected_closed m⟩
  exact arg_fits (a := .reg i) (history trace (summaries_sound p summary_sound) closed start)
    (List.contains_iff_mem.mpr selected) read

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
  have fit := selected_fit reach rootMember rootShape arity (Selection.contains_iff_mem.mp mark) read
  dsimp only at hit
  split at hit <;> rename_i count <;> cases Option.some.inj hit
  · exact ⟨count,shift_eq fit count⟩
  · exact shift_zero fit (by omega)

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
