-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Bits
import Vive.Core.Reference.Primitive

namespace Vive.Core.Reference.ObjectCodec
/-- The packed word of a single object scalar. -/
def gather (data : ByteArray) (off n : Nat) := word (fun i => data[off+i]!) n

def spread (raw : UInt64) (data : ByteArray) (off n : Nat) :=
  (List.range n).foldl (fun bytes i => bytes.set! (off+i) (lane raw i)) data

theorem word_eq (f g : Nat → UInt8) (n : Nat) (same : ∀ i < n, f i = g i) : word f n = word g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := ih (fun i hit => same i (by omega))
    simp only [word, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, same n (by omega)]
    exact congrArg (· ||| place (g n) n) old

theorem byte (data : ByteArray) (i : Nat) : data[i]! = data.data[i]! := by
  by_cases ok : i < data.size
  · rw [getElem!_pos data i ok, getElem!_pos data.data i ok]; rfl
  · rw [getElem!_neg data i ok, getElem!_neg data.data i ok]

private theorem scatter (ids : List Nat) (data : ByteArray) (raw : UInt64) (off i : Nat) (hit : off+i < data.size) :
    (ids.foldl (fun bytes j => bytes.set! (off+j) (lane raw j)) data)[off+i]! =
      if i ∈ ids then lane raw i else data[off+i]! := by
  induction ids generalizing data with
  | nil => simp
  | cons j ids ih =>
    have len : off+i < (data.set! (off+j) (lane raw j)).size := by
      simpa [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds] using hit
    rw [List.foldl_cons, ih _ len]
    by_cases h : i ∈ ids
    · simp [h]
    simp only [List.mem_cons, h, ↓reduceIte, or_false, byte]
    change off+i < data.data.size at hit
    by_cases e : i = j
    · subst j
      simp [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hit]
    · simp [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, e, Ne.symm e]

theorem spread_lane (fit : off+n ≤ data.size) (slot : i < n) : (spread raw data off n)[off+i]! = lane raw i := by
  rw [spread, scatter _ _ _ _ _ (by omega), if_pos (List.mem_range.mpr slot)]

theorem packed {data : ByteArray} (fit : off+n ≤ data.size) (small : n ≤ 8) :
    gather (spread raw data off n) off n = low raw n :=
  (word_eq _ _ _ (fun _ h => spread_lane fit h)).trans (joined raw n small)

def decode (ty : Ty) (bits : UInt64) : Option Value := do
  match ty with
  | .fp p => return .fp p (BitVec.ofNat p.width bits.toNat)
  | .boolean => guard (bits ≤ 1); return .word bits
  | _ =>
    let d ← ty.intDomain?
    let value := d.rep.decode bits
    guard (d.contains value)
    return integerValue d (intWord value)

private theorem collect (xs : List Nat) (f : Nat → UInt64 → UInt64) (init : UInt64) :
    (forIn xs init (fun i a => some (.yield (f i a)))) = some (xs.foldl (fun a i => f i a) init) :=
  List.forIn_pure_yield_eq_foldl (m := Option) f init

theorem read_scalar (ty : Ty) (data : ByteArray) (off : Nat) :
    readObject (.scalar ty) data off = decode ty (gather data off (ObjectShape.scalar ty).layout.size) := by
  rw [readObject]
  simp [collect, Std.Range.forIn_eq_forIn_range', gather, word, place, decode, List.range_eq_range', List.forIn_yield_eq_foldl]
  cases ty <;> rfl

inductive Carrier : Value → UInt64 → Prop
  | word : Carrier (.word w) w
  | octet : Carrier (.octet b) b.toUInt64
  | fp : Carrier (.fp p bits) bits.toNat.toUInt64

theorem write_scalar (ty : Ty) (data : ByteArray) (off : Nat) (holds : Carrier v raw) :
    writeObject (.scalar ty) data off v = spread raw data off (ObjectShape.scalar ty).layout.size := by
  cases holds <;> rw [writeObject.eq_def] <;> simp [Std.Range.forIn_eq_forIn_range', spread, lane, List.range_eq_range', Id.run, bind, pure, List.forIn_yield_eq_foldl]

theorem spread_size (raw : UInt64) (data : ByteArray) (off n : Nat) : (spread raw data off n).size = data.size := by
  unfold spread
  apply List.foldlRecOn (motive := fun x => ByteArray.size x = data.size)
  · rfl
  · intro acc size i _
    simpa [ByteArray.size, ByteArray.set!, Array.set!_eq_setIfInBounds] using size

theorem spread_outside (raw : UInt64) (data : ByteArray) (apart : ¬(off ≤ pos ∧ pos < off+n)) :
    (spread raw data off n).data[pos]? = data.data[pos]? := by
  unfold spread
  apply List.foldlRecOn (motive := fun x : ByteArray => x.data[pos]? = data.data[pos]?)
  · rfl
  · intro acc same i hit
    have hi := List.mem_range.mp hit
    have ne : off+i ≠ pos := by omega
    simpa [ByteArray.set!, Array.set!_eq_setIfInBounds, ne] using same

theorem spread_same {data : ByteArray} (same : ∀ i < n, data.data[off+i]? = some (lane raw i)) :
    spread raw data off n = data := by
  unfold spread
  apply List.foldlRecOn (motive := fun x => x = data)
  · rfl
  · intro acc eq i hit
    subst acc
    obtain ⟨hi,val⟩ := Array.getElem?_eq_some_iff.mp (same i (List.mem_range.mp hit))
    rw [←val]
    obtain ⟨data⟩ := data
    change off + i < data.size at hi
    simp [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi]

end Vive.Core.Reference.ObjectCodec
