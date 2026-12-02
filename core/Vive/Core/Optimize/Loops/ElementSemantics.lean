-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Machine
import Vive.Core.Optimize.Loops.Elements
import Vive.Core.ByteLayout
import Vive.Core.CopyBytes.Fields

namespace Vive.Core.Loops
open Reference Reference.Machine

def WordPath.eval : List WordPath.Assignment → Slots → Result Slots
  | [], slots => pure slots
  | .set d a :: rest, slots => do
    let x ← readArg slots a
    WordPath.eval rest (slots.set! d (some (.word x)))
  | .bin f d a b :: rest, slots => do
    let x ← readArg slots a
    let y ← readArg slots b
    WordPath.eval rest (slots.set! d (some (.word (f.eval x y))))

private theorem nextAt {finish : Nat → Result (Stop × Memory)} (edge : advance program policy start stack mem = .ok (.next next stack mem))
    (history : ∃ n, ∀ fuel, exec program policy (fuel+n) next stack mem = finish fuel) :
    ∃ n, ∀ fuel, exec program policy (fuel+n) start stack mem = finish fuel := by
  obtain ⟨n, later⟩ := history
  refine ⟨n+1, fun fuel => ?_⟩
  rw [Nat.add_succ,exec,edge]
  exact later fuel

/-- Each checked pure path runs its actual word operations, including all
    intervening jumps, then restores the caller at its original success edge.
    The step count is independent of the caller's remaining fuel. -/
theorem WordPath.exec_return (path : WordPath mapper pc ops) (evaluated : WordPath.eval ops slots = .ok out)
    (program : Checked) (policy : RunPolicy) (k : Continuation) (stack : List Continuation) (mem : Memory) :
    ∃ n, ∀ fuel, exec program policy (fuel+n) ⟨mapper,pc,slots⟩ (k :: stack) mem =
      exec program policy fuel {k.caller with pc := k.yes, slots := restoreArgs k.caller.slots k.args (restoreParents k.parents out)} stack mem := by
  induction path generalizing slots with
  | done atPC =>
    simp [WordPath.eval,pure,Except.pure] at evaluated
    subst out
    refine ⟨1, fun fuel => ?_⟩
    simp [exec,advance,atPC,bind,Except.bind,pure,Except.pure]
  | jump atPC rest ih =>
    apply nextAt _ (ih evaluated)
    simp [advance,atPC,bind,Except.bind,pure,Except.pure]
  | @assign pc yes ops d a no atPC rest ih =>
    cases read : readArg slots a with
    | error message => simp [WordPath.eval,read,bind,Except.bind] at evaluated
    | ok x =>
      have tail := ih (slots := slots.set! d (some (.word x))) (by
        simpa [WordPath.eval,read,bind,Except.bind] using evaluated)
      apply nextAt _ tail
      simp [advance,atPC,runOp,read,bind,Except.bind,pure,Except.pure]
  | @bin pc yes ops f d a b no atPC rest ih =>
    cases left : readArg slots a with
    | error message => simp [WordPath.eval,left,bind,Except.bind] at evaluated
    | ok x =>
      cases right : readArg slots b with
      | error message => simp [WordPath.eval,left,right,bind,Except.bind] at evaluated
      | ok y =>
        have tail := ih (slots := slots.set! d (some (.word (f.eval x y)))) (by
          simpa [WordPath.eval,left,right,bind,Except.bind] using evaluated)
        apply nextAt _ tail
        simp [advance,atPC,runOp,left,right,bind,Except.bind,pure,Except.pure]

end Vive.Core.Loops

namespace Vive.Core.Loops.Ordered.Elements
open Reference Reference.Machine

theorem identityByte (b : UInt8) :
    ((UInt64.xor 0 (b.toUInt64 <<< 0) >>> 0) &&& 255).toUInt8 = b := by
  apply UInt8.toBitVec_inj.mp
  simp [UInt64.xor]
  exact BitVec.and_allOnes

/-- An aligned selector identifies a physical byte of every admitted layout,
    including the 48- and 64-bit layouts and either byte order. -/
theorem physicalLane (view : ByteView) (m : Memory) (start j : Nat) (layout : ByteLayout)
    (inside : j < layout.bytes) :
    let lane := if layout.bigEndian then layout.bytes - 1 - j else j
    (view.wordAt m start layout >>> (8*j).toUInt64).toUInt8 =
      m.regions[view.region]![view.start+start+lane]! := by
  dsimp only
  let lane := if layout.bigEndian then layout.bytes - 1 - j else j
  have fitted : lane < layout.bytes := by
    unfold lane
    split <;> omega
  have shift : layout.shiftAt lane = 8*j := by
    cases big : layout.bigEndian <;> simp [ByteLayout.shiftAt,lane,big] <;> omega
  simpa [shift,lane] using CopyBytes.lane_roundtrip view m start lane layout fitted

theorem returnUnchanged {mapper : CheckedProc} (atPC : mapper.code[pc]? = some (.ret true)) (k : Continuation) :
    advance program policy ⟨mapper,pc,slots⟩ (k :: stack) m =
      .ok (.next {k.caller with pc := k.yes, slots := restoreArgs k.caller.slots k.args (restoreParents k.parents slots)} stack m) := by
  simp [advance,atPC,pure,Except.pure,bind,Except.bind]

/-- Two scalar operations on the checked graph implement the complete
    shifted byte projection. Their successor PCs need not be adjacent. -/
structure ShiftMask (mapper : CheckedProc) where
  maskPC : Nat
  returnPC : Nat
  shiftNo : Nat
  maskNo : Nat
  shift : mapper.code[0]? = some (.step (.bin .shr 0 (.reg 0) (.reg 1)) maskPC shiftNo)
  mask : mapper.code[maskPC]? = some (.step (.bin .band 0 (.reg 0) (.lit 255)) returnPC maskNo)
  ret : mapper.code[returnPC]? = some (.ret true)

/-- An element-count guard covers the entire unaligned element in a view. -/
theorem elementFits {i count width capacity : Nat} (inside : i < count)
    (fits : count ≤ capacity / width) : i * width + width ≤ capacity := by
  calc
    i * width + width = (i + 1) * width := (Nat.succ_mul i width).symm
    _ ≤ count * width := Nat.mul_le_mul_right _ inside
    _ ≤ capacity / width * width := Nat.mul_le_mul_right _ fits
    _ ≤ capacity := Nat.div_mul_le_self _ _


/-- The element kernel divides by both field widths before admitting the
    complete input. Its bulk copy, heterogeneous stores and endian-specific
    single-byte loads all stay inside these same two descriptors. -/
theorem guard_bound (m : Elements) (extent : Nat → UInt64) (length : UInt64)
    (input : length = extent m.source) (whole : length.toNat % m.input.bytes = 0)
    (room : length.toNat / m.input.bytes ≤ (extent m.destination).toNat / m.output.bytes) :
    let count := length.toNat / m.input.bytes
    count * m.input.bytes = (extent m.source).toNat ∧
      count * m.output.bytes ≤ (extent m.destination).toNat ∧
      ∀ i < count,
        i * m.input.bytes + m.input.bytes ≤ (extent m.source).toNat ∧
        i * m.output.bytes + m.output.bytes ≤ (extent m.destination).toNat ∧
        ∀ shift < 8*m.input.bytes,
          let lane := if m.input.bigEndian then m.input.bytes - 1 - shift/8 else shift/8
          i * m.input.bytes + lane < (extent m.source).toNat := by
  subst length
  have consumed := Nat.mod_add_div (extent m.source).toNat m.input.bytes
  rw [whole,Nat.zero_add,Nat.mul_comm] at consumed
  refine ⟨consumed,Nat.le_trans (Nat.mul_le_mul_right _ room) (Nat.div_mul_le_self ..),?_⟩
  intro i inside
  have read := elementFits inside (Nat.le_refl _)
  refine ⟨read,elementFits inside room,?_⟩
  intro shift fits
  dsimp only
  split <;> omega

/-- Executing the checked projection takes exactly two word assignments and a
    return. It restores the source caller and carries the same memory. -/
theorem ShiftMask.exec_return (q : ShiftMask mapper) (k : Continuation)
    (sample shift : UInt64) (tail : Slots) :
    let inSlots : Slots := #[some (.word sample),some (.word shift)] ++ tail
    let result := (.band : Bin).eval ((.shr : Bin).eval sample shift) 255
    let outSlots := inSlots.set! 0 (some (.word result))
    exec program policy (fuel+3) ⟨mapper,0,inSlots⟩ (k :: stack) m =
      exec program policy fuel {k.caller with pc := k.yes, slots := restoreArgs k.caller.slots k.args (restoreParents k.parents outSlots)} stack m := by
  dsimp only
  let s : Slots := #[some (.word sample),some (.word shift)] ++ tail
  let middle := s.set! 0 (some (.word ((.shr : Bin).eval sample shift)))
  let shifted := (.shr : Bin).eval sample shift
  let projected := (.band : Bin).eval shifted 255
  let out := s.set! 0 (some (.word projected))
  have r0 : readArg s (.reg 0) = .ok sample := by simp [s,readArg,liveAt,Array.getElem?_append,bind,Except.bind,pure,Except.pure]
  have r1 : readArg s (.reg 1) = .ok shift := by simp [s,readArg,liveAt,Array.getElem?_append,bind,Except.bind,pure,Except.pure]
  have r2 : readArg middle (.reg 0) = .ok shifted := by simp [middle,s,shifted,readArg,liveAt,Array.getElem?_append,bind,Except.bind,pure,Except.pure]
  have overwrite : middle.set! 0 (some (.word projected)) = out := by simp [middle,out,Array.set!_eq_setIfInBounds]
  have first : advance program policy ⟨mapper,0,s⟩ (k :: stack) m = .ok (.next ⟨mapper,q.maskPC,middle⟩ (k :: stack) m) := by
    simp [advance,q.shift,runOp,r0,r1,middle,bind,Except.bind,pure,Except.pure]
  have mask : advance program policy ⟨mapper,q.maskPC,middle⟩ (k :: stack) m = .ok (.next ⟨mapper,q.returnPC,out⟩ (k :: stack) m) := by
    have literal : readArg middle (.lit 255) = .ok 255 := rfl
    rw [← overwrite]
    simp [advance,q.mask,runOp,r2,literal,projected,bind,Except.bind,pure,Except.pure]
  have ret : advance program policy ⟨mapper,q.returnPC,out⟩ (k :: stack) m = .ok (.next {k.caller with pc := k.yes, slots := restoreArgs k.caller.slots k.args (restoreParents k.parents out)} stack m) := by
    simp [advance,q.ret,bind,Except.bind,pure,Except.pure]
  change exec program policy (fuel+3) ⟨mapper,0,s⟩ (k :: stack) m = _
  simp only [exec,first,mask,ret,bind,Except.bind]
  rfl

/-- The byte lanes in the public map body are combined with XOR. The earlier
    field-load interpreter used OR for the same disjoint octets. -/
def assemble (l : ByteLayout) (withOr : Bool) (a b c d : UInt8) : UInt64 :=
  let shifted (i : Nat) (v : UInt8) := (.shl : Bin).eval v.toUInt64 (l.shiftAt i).toUInt64
  let combine (x y : UInt64) := if withOr then x ||| y else x ^^^ y
  let two := combine (shifted 0 a) (shifted 1 b)
  let three := if 2 < l.bytes then combine two (shifted 2 c) else two
  if 3 < l.bytes then combine three (shifted 3 d) else three

private def originalByte (l : ByteLayout) (j : Nat) (a b c d : UInt8) : UInt8 :=
  [a,b,c,d].getD (if l.bigEndian then l.bytes-1-j else j) 0

set_option maxHeartbeats 6000000 in
/-- The ordinary private mapper returns precisely the selected physical octet
    on every admitted aligned selector, for both source layouts. -/
theorem selected_byte (l : ByteLayout) (j : Nat) (withOr : Bool) (a b c d : UInt8)
    (min : 2 ≤ l.bytes) (max : l.bytes ≤ 4) (inside : j < l.bytes) :
    ((.band : Bin).eval ((.shr : Bin).eval (assemble l withOr a b c d) (8*j).toUInt64) 255).toUInt8 =
      originalByte l j a b c d := by
  have lanes : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases lanes with rfl|rfl|rfl|rfl <;> cases l <;> cases withOr <;>
    simp [ByteLayout.bytes] at min max inside
  all_goals
    simp [assemble,originalByte,ByteLayout.shiftAt,ByteLayout.bytes,ByteLayout.bigEndian,IR.Bin.eval,List.getD]
  all_goals
    apply UInt8.toBitVec_inj.mp
    simp only [UInt8.toBitVec_and,UInt8.toBitVec_xor,UInt8.toBitVec_or,UInt64.toBitVec_toUInt8,UInt8.toBitVec_toUInt64,UInt64.toBitVec_xor,UInt64.toBitVec_or,
      UInt64.toBitVec_shiftLeft,UInt64.toBitVec_shiftRight,UInt64.toBitVec_and]
    apply BitVec.eq_of_getLsbD_eq
    intro bit bound
    have choices : bit=0 ∨ bit=1 ∨ bit=2 ∨ bit=3 ∨ bit=4 ∨ bit=5 ∨ bit=6 ∨ bit=7 := by omega
    rcases choices with h|h|h|h|h|h|h|h <;> subst bit <;>
      simp [BitVec.ushiftRight_eq',BitVec.shiftLeft_eq',BitVec.getLsbD_setWidth,← BitVec.getLsbD_eq_getElem]

theorem masked_fits (src shift : UInt64) : (.band : Bin).eval ((.shr : Bin).eval src shift) 255 ≤ 255 := by
  exact UInt64.and_le_right

/-- The dynamic tests in the generated prefix select a whole byte of this
    mapper. All three machine steps return that byte as a word to the original
    continuation, leaving the selector, caller stack and memory intact. -/
theorem ShiftMask.exec_guarded_mapper (projection : ShiftMask mapper) (layout : ByteLayout)
    (min : 2 ≤ layout.bytes) (max : layout.bytes ≤ 4) (k : Continuation)
    (selector : UInt64) (aligned : selector &&& 7 = 0)
    (within : selector.toNat < 8 * layout.bytes)
    (a b c d : UInt8) (tail : Slots) :
    let sample := assemble layout false a b c d
    let slots : Slots := #[some (.word sample), some (.word selector)] ++ tail
    let byte := originalByte layout (selector >>> 3).toNat a b c d
    let result := slots.set! 0 (some (.word byte.toUInt64))
    exec program policy (fuel+3) ⟨mapper,0,slots⟩ (k :: stack) m =
      exec program policy fuel
        { k.caller with
          pc := k.yes
          slots := restoreArgs k.caller.slots k.args (restoreParents k.parents result) } stack m := by
  dsimp only
  let j := (selector >>> 3).toNat
  have index : j = selector.toNat / 8 := by
    simp only [j, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have alignedNat : selector.toNat % 8 = 0 := by
    have bits := congrArg UInt64.toNat aligned
    rw [UInt64.toNat_and] at bits
    change selector.toNat &&& (2^3-1) = 0 at bits
    simpa only [Nat.and_two_pow_sub_one_eq_mod] using bits
  have shift : (8*j).toUInt64 = selector := by
    have n : 8*j = selector.toNat := by omega
    rw [n]; exact UInt64.ofNat_toNat
  have inside : j < layout.bytes := by omega
  have lane := selected_byte layout j false a b c d min max inside
  rw [shift] at lane
  let word := (.band : Bin).eval ((.shr : Bin).eval (assemble layout false a b c d) selector) 255
  have small : word.toNat < 2^8 := by
    have fit := UInt64.le_iff_toNat_le.mp (masked_fits (assemble layout false a b c d) selector)
    change word.toNat ≤ 255 at fit
    omega
  have physical : word = (originalByte layout j a b c d).toUInt64 := by
    apply UInt64.toNat_inj.mp
    have byteNat := congrArg UInt8.toNat lane
    change word.toUInt8.toNat = _ at byteNat
    simpa only [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt small, UInt8.toNat_toUInt64] using byteNat
  have run := projection.exec_return (program := program) (policy := policy)
    (fuel := fuel) (stack := stack) (m := m) k (assemble layout false a b c d) selector tail
  simpa only [word, j] using (physical ▸ run)

/-- Every scalar byte skipped by the counted loop occurs inside the real
    source extent. Its final scalar iteration starts at a complete element. -/
theorem prefix_extent {n w lane i : Nat} (width : 0 < w) (whole : n % w = 0)
    (many : w < n) (laneFits : lane < w) (prior : i < n/w-1) :
    i*w+lane < n ∧ (n/w-1)*w+w = n ∧ n/w-1 < n/w := by
  have countPos : 0 < n/w := (Nat.div_pos (by omega) width)
  have complete : n/w*w = n := by have := Nat.mod_add_div n w; simpa [whole,Nat.mul_comm] using this
  have addOne : n/w-1+1 = n/w := by omega
  have fit := Nat.mul_le_mul_right w (show i+1 ≤ n/w by omega)
  have last := congrArg (· * w) addOne
  change (n/w-1+1)*w = (n/w)*w at last
  simp only [Nat.add_mul,Nat.one_mul] at fit last
  omega

def putByte (dst : ByteView) (i : Nat) (byte : UInt8) (m : Memory) : Memory :=
  {m with regions := m.regions.set! dst.region (m.regions[dst.region]!.set! (dst.start+i) byte)}

private theorem store_in_range (view : readByteView s target = .ok dst)
    (index : readArg s idx = .ok i) (source : readArg s arg = .ok v)
    (available : i.toNat+1 ≤ dst.length) (fits : v ≤ 255) :
    runOp policy s m (.byteStore target idx arg .u8) = .ok ⟨true,s,putByte dst i.toNat v.toUInt8 m⟩ := by
  have max : ByteLayout.u8.maxValue = 255 := by decide
  have noOverflow : ¬ 255 < v := UInt64.not_lt.mpr fits
  simp [runOp,view,index,source,putByte,ByteLayout.bytes,max,noOverflow,Nat.not_lt.mpr available,
    ByteLayout.shiftAt,Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,Except.bind,pure,Except.pure]

private theorem maskedByte (w : UInt64) : (w &&& 255).toUInt8 = w.toUInt8 := by
  rw [UInt64.toUInt8_and]
  apply UInt8.toBitVec_inj.mp
  exact BitVec.and_allOnes

/-- The checked store writes the selected physical byte, in either byte order
    and at every supported element width, while preserving the suspended stack. -/
theorem advance_selected_store (src : ByteView) (r : Nat) (l : ByteLayout) (j : Nat) (inside : j < l.bytes)
    (hit : proc.code[pc]? = some (.step (.byteStore target idx arg .u8) yes no))
    (view : readByteView s target = .ok dst) (index : readArg s idx = .ok i)
    (source : readArg s arg = .ok ((src.wordAt m r l >>> (8*j).toUInt64) &&& 255))
    (available : i.toNat+1 ≤ dst.length) :
    let lane := if l.bigEndian then l.bytes-1-j else j
    advance program policy ⟨proc,pc,s⟩ stack m =
      .ok (.next ⟨proc,yes,s⟩ stack (putByte dst i.toNat m.regions[src.region]![src.start+r+lane]! m)) := by
  dsimp only
  have actual := store_in_range (policy := policy) (m := m) view index source available UInt64.and_le_right
  rw [maskedByte,physicalLane src m r j l inside] at actual
  simp [advance,hit,actual,bind,Except.bind,pure,Except.pure]

private def byteAt (src : ByteView) (j : Nat) (m : Memory) : UInt8 :=
  (m.regions[src.region]!)[src.start+j]!
private theorem get_byte_data (b : ByteArray) (j : Nat) : b[j]! = b.data[j]! := by
  cases b with
  | mk xs =>
    by_cases inside : j < xs.size
    · rw [getElem!_pos (ByteArray.mk xs) j (show j < (ByteArray.mk xs).size by exact inside),getElem!_pos xs j inside]
      rfl
    · rw [getElem!_neg (ByteArray.mk xs) j (show ¬ j < (ByteArray.mk xs).size by exact inside),getElem!_neg xs j inside]

private theorem bytes_other (b : ByteArray) (off : i ≠ j) : (b.set! i v)[j]! = b[j]! := by
  cases b with
  | mk xs =>
    rw [get_byte_data,get_byte_data]
    change (xs.set! i v)[j]! = xs[j]!
    simp [Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,off]

private theorem otherByte (separate : dst.region ≠ src.region ∨ dst.start+i ≠ src.start+j)
    (valid : src.region < m.regions.size) :
    byteAt src j (putByte dst i v m) = byteAt src j m := by
  rcases separate with region | offset
  · simp [byteAt,putByte,Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,region]
  · by_cases region : dst.region = src.region
    · simp [byteAt,putByte,Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,region,Array.getElem?_setIfInBounds_self_of_lt valid,bytes_other _ offset]
    · simp [byteAt,putByte,Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,region]

/-- Native writes only the selected output prefix, in increasing address order. -/
private def writes (dst : ByteView) (pos : Nat) (m : Memory) : List UInt8 → Memory
  | [] => m
  | b :: rest => writes dst (pos+1) (putByte dst pos b m) rest

private theorem source_unchanged_aux (bytes : List UInt8)
    (valid : src.region < m.regions.size)
    (disjoint : ∀ k, k < bytes.length → dst.region ≠ src.region ∨ dst.start+(pos+k) ≠ src.start+j) :
    byteAt src j (writes dst pos m bytes) = byteAt src j m := by
  induction bytes generalizing m pos with
  | nil => rfl
  | cons b rest ih =>
    have stillValid : src.region < (putByte dst pos b m).regions.size := by
      simpa [putByte,Array.set!_eq_setIfInBounds] using valid
    have next : ∀ k, k < rest.length → dst.region ≠ src.region ∨ dst.start+(pos+1+k) ≠ src.start+j := by
      intro k bound
      have h := disjoint (k+1) (by simp;omega)
      simpa [Nat.add_assoc,Nat.add_comm 1 k] using h
    change byteAt src j (writes dst (pos+1) (putByte dst pos b m) rest) = _
    rw [ih stillValid next]
    exact otherByte (by simpa using disjoint 0 (by simp)) valid

/-- Separate backing or disjoint byte intervals suffice for every source byte
    to survive an arbitrary output prefix, including adjacent views of one backing. -/
theorem source_after_prefix (bytes : List UInt8) (valid : src.region < m.regions.size)
    (inside : j < src.length)
    (separate : dst.region ≠ src.region ∨ dst.start+pos+bytes.length ≤ src.start ∨
      src.start+src.length ≤ dst.start+pos) :
    byteAt src j (writes dst pos m bytes) = byteAt src j m := by
  apply source_unchanged_aux bytes valid
  intro k bound
  rcases separate with region|before|after
  · exact Or.inl region
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)

private def laneIndex (l : ByteLayout) (j : Nat) :=
  if l.bigEndian then l.bytes-1-j else j

private theorem lane_lt (jlt : j < l.bytes) : laneIndex l j < l.bytes := by
  unfold laneIndex
  split <;> omega

private def mappedByte (src : ByteView) (r : Nat) (l : ByteLayout) (j : Nat) (m : Memory) : UInt8 :=
  ((src.wordAt m r l >>> (8*j).toUInt64) &&& 255).toUInt8

private theorem map_reads_lane (src : ByteView) (r : Nat) (l : ByteLayout) (j : Nat) (m : Memory)
    (inside : j < l.bytes) : mappedByte src r l j m = byteAt src (r+laneIndex l j) m := by
  simpa only [mappedByte,maskedByte,byteAt,laneIndex,Nat.add_assoc] using physicalLane src m r j l inside

/-- Read one element from the current memory, then publish its output byte. -/
private def runPrefix (dst : ByteView) (width : Nat) (read : Nat → Memory → UInt8)
    (n r pos : Nat) (m : Memory) : Memory :=
  match n with
  | 0 => m
  | count+1 =>
    runPrefix dst width read count (r+width) (pos+1) (putByte dst pos (read r m) m)

/-- Preserving source order gives the original memory at every prefix,
    including overlapping views where a store changes a subsequent input. -/
theorem orderedProjection (src dst : ByteView) (l : ByteLayout) (j : Nat) (inside : j < l.bytes)
    (n r pos : Nat) (m : Memory) :
    runPrefix dst l.bytes (fun i m => mappedByte src i l j m) n r pos m =
      runPrefix dst l.bytes (fun i m => byteAt src (i+laneIndex l j) m) n r pos m := by
  congr 1
  funext i memory
  exact map_reads_lane src i l j memory inside

/-- The counted native loop can take every source byte from its entry memory.
    Disjoint ranges permit this even when both views belong to one backing. -/
private def sampledPrefix (src : ByteView) (l : ByteLayout) (j : Nat) (entry : Memory) (n r : Nat) : List UInt8 :=
  match n with
  | 0 => []
  | count+1 => byteAt src (r+laneIndex l j) entry :: sampledPrefix src l j entry count (r+l.bytes)

private theorem prefix_agrees (src dst : ByteView) (l : ByteLayout) (j : Nat) (inside : j < l.bytes)
    (n r pos : Nat) (entry m : Memory) (live : src.region < m.regions.size)
    (extent : r+n*l.bytes ≤ src.length)
    (ranges : dst.region ≠ src.region ∨ dst.start+pos+n ≤ src.start ∨ src.start+src.length ≤ dst.start+pos)
    (agree : ∀ off, off < src.length → byteAt src off m = byteAt src off entry) :
    runPrefix dst l.bytes (fun i m => mappedByte src i l j m) n r pos m = writes dst pos m (sampledPrefix src l j entry n r) := by
  induction n generalizing r pos m with
  | zero => rfl
  | succ n ih =>
    have ext : r + n*l.bytes+l.bytes ≤ src.length := by simpa [Nat.succ_mul,Nat.add_assoc] using extent
    have lane : r+laneIndex l j < src.length := by have := lane_lt inside; omega
    have same := (map_reads_lane src r l j m inside).trans (agree _ lane)
    let v := byteAt src (r+laneIndex l j) entry
    let next := putByte dst pos v m
    have stillLive : src.region < next.regions.size := by simpa [next,putByte,Array.set!_eq_setIfInBounds] using live
    have nextAgree : ∀ off, off < src.length → byteAt src off next = byteAt src off entry := by
      intro off bound
      have sep : dst.region ≠ src.region ∨ dst.start+pos ≠ src.start+off := by
        rcases ranges with different|before|after
        · exact Or.inl different
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      exact (otherByte (v := v) sep live).trans (agree off bound)
    have nextRanges : dst.region ≠ src.region ∨ dst.start+(pos+1)+n ≤ src.start ∨ src.start+src.length ≤ dst.start+(pos+1) := by
      rcases ranges with different|before|after
      · exact Or.inl different
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    simp only [runPrefix,sampledPrefix,writes,same]
    exact ih (r+l.bytes) (pos+1) next stillLive (by omega) nextRanges nextAgree

/-- At any length, the ordinary sequential pixel reads and writes produce the
    same entire memory as copying the selected lane out of the entry buffer.
    The caller's remaining computation can observe that same memory. -/
theorem projected_prefix (src dst : ByteView) (l : ByteLayout) (j : Nat) (inside : j < l.bytes)
    (n r pos : Nat) (m : Memory) (live : src.region < m.regions.size)
    (extent : r+n*l.bytes ≤ src.length)
    (ranges : dst.region ≠ src.region ∨ dst.start+pos+n ≤ src.start ∨ src.start+src.length ≤ dst.start+pos) :
    runPrefix dst l.bytes (fun i m => mappedByte src i l j m) n r pos m = writes dst pos m (sampledPrefix src l j m n r) :=
  prefix_agrees src dst l j inside n r pos m m live extent ranges (fun _ _ => rfl)

end Vive.Core.Loops.Ordered.Elements
