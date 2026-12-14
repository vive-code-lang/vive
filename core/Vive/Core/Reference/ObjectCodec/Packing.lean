-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Contents
import Vive.Core.Reference.ObjectCodec.Bits
import Vive.Core.Reference.Views

namespace Vive.Core.Reference.ObjectCodec
theorem word_eq (f g : Nat → UInt8) (n : Nat) (same : ∀ i < n, f i = g i) : word f n = word g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := ih (fun i hit => same i (by omega))
    simp only [word, Nat.fold_succ, same n (by omega)]
    exact congrArg (· ||| place (g n) n) old

theorem byte (data : ByteArray) (i : Nat) : data[i]! = data.data[i]! :=
  CopyBytes.data_read data i

theorem spread_lane (fit : off+n ≤ data.size) (slot : i < n) : (spread raw data off n)[off+i]! = lane raw i :=
  CopyBytes.write_lane data fit slot

theorem packed {data : ByteArray} (fit : off+n ≤ data.size) (small : n ≤ 8) :
    gather (spread raw data off n) off n = low raw n :=
  (word_eq _ _ _ (fun _ h => spread_lane fit h)).trans (joined raw n small)

theorem read_scalar (ty : Ty) (data : ByteArray) (off : Nat) :
    readObject (.scalar ty) data off = decode ty (gather data off (ObjectShape.scalar ty).layout.size) := by
  rw [readObject.eq_def]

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
