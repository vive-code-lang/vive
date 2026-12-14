-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Contents
import Vive.Core.Reference.ObjectCodec.Bits
import Vive.Core.Reference.Views

namespace Vive.Core.Reference.ObjectCodec
/-- The packed word of a single object scalar. -/
def gather (data : ByteArray) (off n : Nat) := word (fun i => data[off+i]!) n

def spread (raw : UInt64) (data : ByteArray) (off n : Nat) :=
  CopyBytes.writeBytes data off (lane raw) n

theorem word_eq (f g : Nat → UInt8) (n : Nat) (same : ∀ i < n, f i = g i) : word f n = word g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := ih (fun i hit => same i (by omega))
    simp only [word, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, same n (by omega)]
    exact congrArg (· ||| place (g n) n) old

theorem byte (data : ByteArray) (i : Nat) : data[i]! = data.data[i]! :=
  CopyBytes.data_read data i

theorem spread_lane (fit : off+n ≤ data.size) (slot : i < n) : (spread raw data off n)[off+i]! = lane raw i :=
  CopyBytes.write_lane data fit slot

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

theorem write_scalar (ty : Ty) (data : ByteArray) (off : Nat) (holds : Carrier v raw) :
    writeObject (.scalar ty) data off v = spread raw data off (ObjectShape.scalar ty).layout.size := by
  cases holds <;> rw [writeObject.eq_def] <;> rfl

theorem spread_size (raw : UInt64) (data : ByteArray) (off n : Nat) : (spread raw data off n).size = data.size :=
  CopyBytes.write_size data off n (lane raw)

theorem spread_outside (raw : UInt64) (data : ByteArray) (apart : ¬(off ≤ pos ∧ pos < off+n)) :
    (spread raw data off n).data[pos]? = data.data[pos]? :=
  CopyBytes.write_outside? data n (by omega)

theorem spread_same {data : ByteArray} (same : ∀ i < n, data.data[off+i]? = some (lane raw i)) :
    spread raw data off n = data := CopyBytes.write_same data same

end Vive.Core.Reference.ObjectCodec
