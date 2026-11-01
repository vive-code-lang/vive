import Vive.Values.ReferenceHistory
import Vive.BitCount

/-! Lower an unsigned shift-to-zero counting loop to the bit length of its
    incoming word. Each omitted iteration writes only the word and a distinct
    accumulator. Entry through a retained interior label still executes normally. -/
namespace Vive.Values.ShiftRuns

private def width (n : Nat) := if n = 0 then 0 else n.log2 + 1

private theorem width_step (n : Nat) (pos : n ≠ 0) : width n = width (n / 2) + 1 := by
  by_cases big : 2 ≤ n
  · have hn : n / 2 ≠ 0 := by omega
    simp only [width, if_neg pos, if_neg hn]
    conv => lhs; rw [Nat.log2, if_pos big]
  · have : n = 1 := by omega
    subst n
    simp [width, Nat.log2]

private theorem nat_count (x : UInt64) : 64 - (BitEnd.count .high x).toNat = width x.toNat := by
  by_cases z : x = 0
  · subst x; decide
  · have nz : x.toNat ≠ 0 := fun zero => z (UInt64.toNat_inj.mp zero)
    have small := (Nat.log2_lt nz).2 (UInt64.toNat_lt x)
    have fit : 63 - x.toNat.log2 < 2^64 := by omega
    simp [BitEnd.count, z, width, nz, Nat.mod_eq_of_lt fit]
    omega

private def half (x : UInt64) := (.shr : Bin).eval x 1

private theorem half_nat (x : UInt64) : (half x).toNat = x.toNat / 2 := by
  simp [half, IR.Bin.eval, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

/-- The scalar recurrence of the two checked operations, including unsigned
    accumulator wrap. Its only terminal word is zero. -/
inductive Counted (increment : UInt64) : UInt64 → UInt64 → UInt64 → Prop where
  | zero (a) : Counted increment 0 a a
  | step (nonzero : x ≠ 0) (tail : Counted increment (half x) (a + increment) out) :
      Counted increment x a out

def total (x a increment : UInt64) := a + (64 - (BitEnd.high.count x)) * increment

private theorem total_width (x a d : UInt64) :
    total x a d = a + (width x.toNat).toUInt64 * d := by
  have bound := BitEnd.count_le .high x
  have bits := nat_count x
  have diff : (64 : UInt64) - BitEnd.high.count x = (width x.toNat).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr bound)]
    change 64 - (BitEnd.high.count x).toNat = width x.toNat % 2^64
    rw [Nat.mod_eq_of_lt (by omega : width x.toNat < 2^64)]
    exact bits
  simp only [total, diff]

theorem counted_total (x a increment : UInt64) : Counted increment x a (total x a increment) := by
  generalize n_eq : x.toNat = n
  induction n using Nat.strongRecOn generalizing x a with
  | ind n ih =>
    by_cases z : x = 0
    · subst x; simpa [total, BitEnd.count] using (Counted.zero (increment := increment) a)
    · have pos : n ≠ 0 := fun hz => z (UInt64.toNat_inj.mp (n_eq.trans hz))
      have hs := width_step n pos
      have less : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have hn : (half x).toNat = n / 2 := by rw [half_nat,n_eq]
      have more := Counted.step z (ih (n/2) less (half x) (a + increment) hn)
      rw [total_width, hn] at more
      rw [total_width, n_eq, hs]
      have commute (i j k : UInt64) : i + (j + k) = j + (i + k) := by
        rw [← UInt64.add_assoc, UInt64.add_comm i j, UInt64.add_assoc]
      simpa [UInt64.ofNat_add, UInt64.add_mul, UInt64.add_assoc, UInt64.add_comm, commute] using more

private def Edge (p : CheckedProc) (pc target : Nat) :=
  pc = target ∨ p.code[pc]? = some (.jump target)

private def edge? (p : CheckedProc) (pc target : Nat) : Option (PLift (Edge p pc target)) :=
  if same : pc = target then some ⟨Or.inl same⟩ else
    match j : p.code[pc]? with
    | some (.jump k) => if h : k = target then some ⟨Or.inr (by simpa [h] using j)⟩ else none
    | _ => none

private def next (p : CheckedProc) (pc : Nat) : Nat := match p.code[pc]? with
  | some (.jump k) => k
  | _ => pc

private def Path (p : CheckedProc) (head first shiftPC bumpPC afterShift afterBump : Nat) :=
  (first = shiftPC ∧ Edge p afterShift bumpPC ∧ Edge p afterBump head) ∨
  (first = bumpPC ∧ Edge p afterBump shiftPC ∧ Edge p afterShift head)

private def path? (p : CheckedProc) (head first shiftPC bumpPC afterShift afterBump : Nat) :
    Option (PLift (Path p head first shiftPC bumpPC afterShift afterBump)) := do
  if h : first = shiftPC then
    let between ← edge? p afterShift bumpPC
    let back ← edge? p afterBump head
    return ⟨Or.inl ⟨h,between.down,back.down⟩⟩
  else if h : first = bumpPC then
    let between ← edge? p afterBump shiftPC
    let back ← edge? p afterShift head
    return ⟨Or.inr ⟨h,between.down,back.down⟩⟩
  else none

/-- Both orders of the two independent updates count the same iterations.
    The checked instructions and any intervening jump are part of the witness. -/
structure Loop (p : CheckedProc) (head : Nat) where
  word : Nat
  accumulator : Nat
  increment : UInt64
  finish : Nat
  first : Nat
  shiftPC : Nat
  bumpPC : Nat
  afterShift : Nat
  afterBump : Nat
  shiftNo : Nat
  bumpNo : Nat
  distinct : word ≠ accumulator
  test : p.code[head]? = some (.step (.cmp .eq (.reg word) (.lit 0)) finish first)
  shift : p.code[shiftPC]? = some (.step (.bin .shr word (.reg word) (.lit 1)) afterShift shiftNo)
  bump : p.code[bumpPC]? = some (.step (.bin .add accumulator (.reg accumulator) (.lit increment)) afterBump bumpNo)
  path : Path p head first shiftPC bumpPC afterShift afterBump

private def pair? (p : CheckedProc) (first : Nat) : Option (Nat × Nat) :=
  match p.code[first]? with
  | some (.step (.bin .shr ..) yes _) => some (first, next p yes)
  | some (.step (.bin .add ..) yes _) => some (next p yes, first)
  | _ => none

def find? (p : CheckedProc) (head : Nat) : Option (Loop p head) :=
  match t : p.code[head]? with
  | some (.step (.cmp .eq (.reg x) (.lit z)) finish first) =>
    if hz : z = 0 then do
      let (shiftPC,bumpPC) ← pair? p first
      match shift : p.code[shiftPC]? with
      | some (.step (.bin .shr dst (.reg src) (.lit k)) afterShift shiftNo) =>
        if hw : dst = x ∧ src = x ∧ k = 1 then
          match bump : p.code[bumpPC]? with
          | some (.step (.bin .add a (.reg fromSlot) (.lit d)) afterBump bumpNo) =>
            if ha : fromSlot = a ∧ x ≠ a then do
              let path ← path? p head first shiftPC bumpPC afterShift afterBump
              return { word := x, accumulator := a, increment := d, finish, first, shiftPC, bumpPC, afterShift, afterBump,
                       shiftNo, bumpNo, distinct := ha.2, test := by simpa [hz] using t,
                       shift := by simpa [hw.1, hw.2.1, hw.2.2] using shift,
                       bump := by simpa [ha.1] using bump, path := path.down }
            else none
          | _ => none
        else none
      | _ => none
    else none
  | _ => none

open Reference

private def frame (loop : Loop p head) (s : Slots) (x a : UInt64) :=
  (s.set! loop.word (some (.word x))).set! loop.accumulator (some (.word a))

private theorem read_word (q : Loop p head) (s : Slots) (hx : q.word < s.size) (x a : UInt64) :
    readArg (frame q s x a) (.reg q.word) = .ok x := by
  simp [frame,readArg,liveAt,Array.set!_eq_setIfInBounds,q.distinct,Ne.symm q.distinct,
        Array.getElem?_setIfInBounds_self_of_lt hx,bind,Except.bind,pure,Except.pure]

private theorem read_acc (q : Loop p head) (s : Slots) (ha : q.accumulator < s.size) (x a : UInt64) :
    readArg (frame q s x a) (.reg q.accumulator) = .ok a := by
  have get : (frame q s x a)[q.accumulator]? = some (some (.word a)) := by
    simp only [frame,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,Array.size_setIfInBounds,if_pos ha]
  simp [readArg,liveAt,get,bind,Except.bind,pure,Except.pure]

private theorem write_word (q : Loop p head) (s : Slots) (x a y : UInt64) :
    (frame q s x a).set! q.word (some (.word y)) = frame q s y a := by
  simp only [frame,Array.set!_eq_setIfInBounds]
  rw [Array.setIfInBounds_comm _ _ (Ne.symm q.distinct)]
  simp

private theorem write_acc (q : Loop p head) (s : Slots) (x a b : UInt64) :
    (frame q s x a).set! q.accumulator (some (.word b)) = frame q s x b := by
  simp [frame,Array.set!_eq_setIfInBounds]

private theorem follow_edge (e : Edge p pc target) (h : History prog policy p initial pc state) :
    History prog policy p initial target state := by
  rcases e with eq | jump
  · rwa [← eq]
  · exact History.jump h jump

/-- The empty loop exits without reading or initializing the accumulator. -/
theorem history_zero (q : Loop p head) (mem : Memory) (read : readArg s (.reg q.word) = .ok 0)
    (start : History prog policy p initial head s) : History prog policy p initial q.finish s := by
  apply History.op start q.test (m := mem) (out := ⟨true,s,mem⟩)
  rw [runOp,read]
  rfl

/-- Starting at the recognized header, its checked scalar instructions reach
    the exact emitted exit frame with the same memory and untouched slots.
    The proof also applies after entry through an interior label. -/
theorem history_total (q : Loop p head) (base : Slots) (mem : Memory)
    (hx : q.word < base.size) (ha : q.accumulator < base.size) (x a : UInt64)
    (start : History prog policy p initial head (frame q base x a)) :
    History prog policy p initial q.finish (frame q base 0 (total x a q.increment)) := by
  have follow {w seed out} (n : Counted q.increment w seed out) :
      History prog policy p initial head (frame q base w seed) →
      History prog policy p initial q.finish (frame q base 0 out) := by
    induction n with
    | zero a =>
      intro h
      have test : runOp policy (frame q base 0 a) mem (.cmp .eq (.reg q.word) (.lit 0)) =
          .ok ⟨true,frame q base 0 a,mem⟩ := by
        rw [runOp, read_word q base hx]
        rfl
      exact History.op h q.test test
    | @step x seed out nz _ tail =>
      intro h
      have test : runOp policy (frame q base x seed) mem (.cmp .eq (.reg q.word) (.lit 0)) =
          .ok ⟨false,frame q base x seed,mem⟩ := by
        rw [runOp, read_word q base hx]
        simp [readArg,IR.Cmp.eval,nz,pure,Except.pure,bind,Except.bind]
      have shift (v b : UInt64) (atShift : History prog policy p initial q.shiftPC (frame q base v b)) :
          History prog policy p initial q.afterShift (frame q base (half v) b) := by
        apply History.op atShift q.shift (m := mem) (out := ⟨true,frame q base (half v) b,mem⟩)
        rw [runOp, read_word q base hx]
        simp [readArg,half,pure,Except.pure,bind,Except.bind]
        exact write_word q base v b _
      have bump (v b : UInt64) (atBump : History prog policy p initial q.bumpPC (frame q base v b)) :
          History prog policy p initial q.afterBump (frame q base v (b + q.increment)) := by
        apply History.op atBump q.bump (m := mem) (out := ⟨true,frame q base v (b + q.increment),mem⟩)
        rw [runOp, read_acc q base ha]
        simp [readArg,IR.Bin.eval,pure,Except.pure,bind,Except.bind]
        exact write_acc q base v b _
      have first : History prog policy p initial q.first (frame q base x seed) := History.op h q.test test
      apply tail
      rcases q.path with ⟨fst, between, back⟩ | ⟨fst, between, back⟩
      · rw [fst] at first
        exact follow_edge back (bump _ _ (follow_edge between (shift _ _ first)))
      · rw [fst] at first
        exact follow_edge back (shift _ _ (follow_edge between (bump _ _ first)))
  exact follow (counted_total x a q.increment) start

end Vive.Values.ShiftRuns
