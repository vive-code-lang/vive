import Std.Tactic.BVDecide

namespace Vive.Std.AsciiCase

def mapped (raw : BitVec 8) (uppercase : Bool) : BitVec 8 :=
  let first : BitVec 64 := if uppercase then 97 else 65
  let distance := (raw.zeroExtend 64 - first) &&& 255
  raw ^^^ (if distance < 26 then 32 else 0)

theorem mapped_lower (raw : BitVec 8) :
    mapped raw false = (if 65 ≤ raw ∧ raw ≤ 90 then raw ||| 32 else raw) := by
  unfold mapped
  bv_decide

theorem mapped_upper (raw : BitVec 8) :
    mapped raw true = (if 97 ≤ raw ∧ raw ≤ 122 then raw &&& 223 else raw) := by
  unfold mapped
  bv_decide

end Vive.Std.AsciiCase
