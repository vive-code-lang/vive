import Vive.Values.IdentityMap
import Vive.Values.CopyBytes.Fields

namespace Vive.Values.SwapPair
open Reference Reference.Machine

/-- Storing a word in the opposite byte order writes the mirrored source byte
    at every lane, including when the source address is unaligned. -/
theorem opposite_store_lane (src : ByteView) (m : Memory) (start lane : Nat)
    (input output : ByteLayout) (same : input.bytes = output.bytes)
    (opposite : output.bigEndian = !input.bigEndian) (inside : lane < input.bytes) :
    (src.wordAt m start input >>> (output.shiftAt lane).toUInt64).toUInt8 =
      m.regions[src.region]![src.start + start + (input.bytes - 1 - lane)]! := by
  have mirrored : input.bytes - 1 - lane < input.bytes := by omega
  have shift : output.shiftAt lane = input.shiftAt (input.bytes - 1 - lane) := by
    simp only [ByteLayout.shiftAt, ← same, opposite]
    cases h : input.bigEndian <;> simp [h] <;> omega
  rw [shift]
  exact CopyBytes.lane_roundtrip src m start _ input mirrored

theorem native_word (hi lo : BitVec 8) :
    let word := hi ++ lo
    (word <<< 8 ||| word >>> 8) = lo ++ hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append]
  have cancel : 8+bit-8 = bit := by omega
  by_cases low : bit < 8
  · simp [inside,low,cancel,show ¬ 8+bit < 8 by omega]
  · have first : bit-8 < 8 := by omega
    simp [inside,low,first,cancel,show ¬ 8+bit < 8 by omega,BitVec.getLsbD_ge hi bit (by omega)]

private def order : Bool → ByteLayout
  | false => .u16le
  | true => .u16be

/-- This is the pair of shifts and XORs in the ordinary checked map loop. -/
def assemble (first second : UInt8) (big : Bool) : UInt64 :=
  (0 ^^^ (first.toUInt64 <<< ((order big).shiftAt 0).toUInt64)) ^^^
    (second.toUInt64 <<< ((order big).shiftAt 1).toUInt64)

theorem assembled_lane (first second : UInt8) (big : Bool) {lane : Nat} (inside : lane < 2) :
    ((assemble first second big >>> ((order (!big)).shiftAt lane).toUInt64) &&& 255).toUInt8 =
      if lane == 0 then second else first := by
  have which : lane = 0 ∨ lane = 1 := by omega
  rcases which with rfl | rfl <;> cases big
  all_goals simp [assemble,order,ByteLayout.shiftAt,ByteLayout.bigEndian,ByteLayout.bytes]
  all_goals apply UInt8.toBitVec_inj.mp
  all_goals simp only [UInt8.toBitVec_and,UInt8.toBitVec_xor,UInt64.toBitVec_toUInt8,UInt8.toBitVec_toUInt64,UInt64.toBitVec_xor,
    UInt64.toBitVec_shiftLeft,UInt64.toBitVec_shiftRight,UInt64.toBitVec_and]
  all_goals apply BitVec.eq_of_getLsbD_eq; intro bit bound
  all_goals
    have choices : bit=0 ∨ bit=1 ∨ bit=2 ∨ bit=3 ∨ bit=4 ∨ bit=5 ∨ bit=6 ∨ bit=7 := by omega
    rcases choices with h|h|h|h|h|h|h|h <;> subst bit <;>
      simp [BitVec.ushiftRight_eq',BitVec.shiftLeft_eq',BitVec.getLsbD_setWidth,← BitVec.getLsbD_eq_getElem]

theorem assembled_fits (first second : UInt8) (big : Bool) :
    assemble first second big ≤ (order (!big)).maxValue := by
  have small (x : UInt8) : x.toNat < 2^16 := by have := UInt8.toNat_lt x; omega
  have high (x : UInt8) : (x.toNat <<< 8) % 2^64 < 2^16 := by
    apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
    rw [Nat.shiftLeft_eq]
    have := UInt8.toNat_lt x
    omega
  apply UInt64.le_iff_toNat_le.mpr
  cases big <;> simp [assemble,order,ByteLayout.shiftAt,ByteLayout.bigEndian,ByteLayout.bytes,ByteLayout.maxValue]
  · exact Nat.le_of_lt_succ (Nat.xor_lt_two_pow (small first) (high second))
  · exact Nat.le_of_lt_succ (Nat.xor_lt_two_pow (high first) (small second))

def putByte (dst : ByteView) (i : Nat) (b : UInt8) (m : Memory) : Memory :=
  {m with regions := m.regions.set! dst.region (m.regions[dst.region]!.set! (dst.start+i) b)}

/-- A successful byte store in the interpreter carries its full memory effect. -/
inductive Wrote (dst : ByteView) (pos : Nat) (val : UInt64) (m out : Memory) : Prop
  | made (view : readByteView s owner = .ok dst) (index : readArg s idx = .ok i)
    (atPos : i.toNat = pos) (value : readArg s a = .ok val)
    (step : runOp policy s m (.byteStore owner idx a .u8) = .ok ⟨true,s,out⟩) :
    Wrote dst pos val m out

theorem Wrote.effect (h : Wrote dst pos val m out) :
    out = putByte dst pos val.toUInt8 m := by
  cases h with
  | made view index atPos value step =>
    subst pos
    simp only [runOp,view,index,value,bind,Except.bind] at step
    split at step
    · simp [pure,Except.pure] at step
    · simp [putByte,ByteLayout.bytes,ByteLayout.shiftAt,Std.Range.forIn_eq_forIn_range',
        List.range',Id.run,bind,Except.bind,pure,Except.pure] at step ⊢
      exact step.symm

private def output (first second : UInt8) (big : Bool) (lane : Nat) :=
  (assemble first second big >>> ((order (!big)).shiftAt lane).toUInt64) &&& 255

theorem paired_stores (first second : UInt8)
    (a : Wrote dst pos (output first second big 0) m intermediate)
    (b : Wrote dst (pos+1) (output first second big 1) intermediate out) :
    out = putByte dst (pos+1) first (putByte dst pos second m) := by
  rw [b.effect,a.effect]
  simp only [output,assembled_lane first second big (by decide : 0 < 2),
    assembled_lane first second big (by decide : 1 < 2)]
  rfl

private theorem overwrite (s : Slots) (different : byte ≠ sample) (a b x y : Option Value) :
    ((((s.set! sample a).set! byte b).set! sample x).set! byte y) =
      (s.set! sample x).set! byte y := by
  simp only [Array.set!_eq_setIfInBounds]
  rw [Array.setIfInBounds_comm b x different]
  simp

/-- The canonical map begins each element by resetting the sample and loading
    its first source byte. After those two real steps the old private values
    are unobservable, including by arbitrary remaining code and caller frames. -/
theorem resume_last (p : CheckedProc) (different : byte ≠ sample)
    (zeroPC : p.code[pc]? = some (.step (.set sample (.lit 0)) next bad))
    (loadPC : p.code[next]? = some (.step (.byteLoad byte owner idx .u8) yes no))
    (view : readByteView (s.set! sample (some (.word 0))) owner = .ok src)
    (index : readArg (s.set! sample (some (.word 0))) idx = .ok i)
    (oldView : readByteView (((s.set! sample a).set! byte b).set! sample (some (.word 0))) owner = .ok src)
    (oldIndex : readArg (((s.set! sample a).set! byte b).set! sample (some (.word 0))) idx = .ok i)
    (room : i.toNat + ByteLayout.u8.bytes ≤ src.length) :
    exec prog policy fuel ⟨p,pc,(s.set! sample a).set! byte b⟩ stack m =
      exec prog policy fuel ⟨p,pc,s⟩ stack m := by
  cases fuel with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => simp [exec,advance,zeroPC,runOp,readArg,bind,Except.bind,pure,Except.pure]
    | succ n =>
      have zeroArg (slots : Slots) : readArg slots (.lit 0) = .ok 0 := rfl
      have same := overwrite s different a b (some (.word 0))
        (some (.word (src.wordAt m i.toNat .u8)))
      simp only [Array.set!_eq_setIfInBounds] at view index oldView oldIndex same
      simp [exec,advance,zeroPC,loadPC,runOp,view,index,oldView,oldIndex,
        Nat.not_lt.mpr room,zeroArg,bind,Except.bind,pure,Except.pure,same]

theorem prefix_extent (n : Nat) (whole : n % 2 = 0) (many : 2 < n) :
    2 * (n/2-1) = n-2 ∧ n-2+2 = n ∧ 0 < n/2-1 := by omega

end Vive.Values.SwapPair
