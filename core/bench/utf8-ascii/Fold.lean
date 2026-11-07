import Std.Tactic.BVDecide

namespace Vive.Std.Ascii

def asciiLower (x : BitVec 8) : BitVec 8 :=
  if 65 ≤ x ∧ x ≤ 90 then x ||| 32 else x

def pack (a b c d e f g h : BitVec 8) : BitVec 64 :=
  a ++ b ++ c ++ d ++ e ++ f ++ g ++ h

/-- This is the eight-lane arithmetic used by fold_ascii_word. The two
    bounded additions do not carry between lanes. -/
def foldWord (x : BitVec 64) : BitVec 64 :=
  let seven := x &&& 0x7f7f7f7f7f7f7f7f
  let first := seven + 0x3f3f3f3f3f3f3f3f
  let stop := seven + 0x2525252525252525
  let caps := (first ^^^ stop) &&& 0x8080808080808080 &&& ~~~x
  x ||| (caps >>> 2)

theorem folds_each_octet (a b c d e f g h : BitVec 8) :
    foldWord (pack a b c d e f g h) =
      pack (asciiLower a) (asciiLower b) (asciiLower c) (asciiLower d)
           (asciiLower e) (asciiLower f) (asciiLower g) (asciiLower h) := by
  unfold foldWord pack asciiLower
  bv_decide

end Vive.Std.Ascii
