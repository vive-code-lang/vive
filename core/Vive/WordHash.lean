import Std

namespace Vive.Collections

/-- The table stores this reversible encoding instead of a second copy of each key. -/
def mixKey (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 13787848793156543929
  let x := (x ^^^ (x >>> 27)) * 10723151780598845931
  x ^^^ (x >>> 31)

private theorem undoShift (x : BitVec 64) (n : Nat) (wide : 64 ≤ n + (n+n)) :
    let y := x ^^^ (x >>> n); y ^^^ (y >>> n) ^^^ (y >>> (n+n)) = x := by
  have join (a : BitVec 64) (i j : Nat) : (a >>> i) >>> j = a >>> (i+j) := by
    ext k
    simp [Nat.add_assoc]
  dsimp only
  simp only [BitVec.ushiftRight_xor_distrib, join, BitVec.ushiftRight_eq_zero wide, BitVec.xor_zero]
  calc _ = x ^^^ (((x >>> n) ^^^ (x >>> n)) ^^^ ((x >>> (n+n)) ^^^ (x >>> (n+n)))) := by ac_rfl
       _ = x := by simp

private theorem undo30 (x : UInt64) :
    let y := x ^^^ (x >>> 30); y ^^^ (y >>> 30) ^^^ (y >>> 60) = x :=
  UInt64.toBitVec_inj.mp (undoShift x.toBitVec 30 (by decide))

private theorem undo27 (x : UInt64) :
    let y := x ^^^ (x >>> 27); y ^^^ (y >>> 27) ^^^ (y >>> 54) = x :=
  UInt64.toBitVec_inj.mp (undoShift x.toBitVec 27 (by decide))

private theorem undo31 (x : UInt64) :
    let y := x ^^^ (x >>> 31); y ^^^ (y >>> 31) ^^^ (y >>> 62) = x :=
  UInt64.toBitVec_inj.mp (undoShift x.toBitVec 31 (by decide))

private theorem undoMul (x c inv : UInt64) (inverse : c * inv = 1) : x * c * inv = x := by
  apply UInt64.toBitVec_inj.mp
  have hi := congrArg UInt64.toBitVec inverse
  simp at hi ⊢
  simp [BitVec.mul_assoc, hi]

def unmixKey (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 31) ^^^ (x >>> 62)) * 3573116690164977347
  let x := (x ^^^ (x >>> 27) ^^^ (x >>> 54)) * 10871156337175269513
  x ^^^ (x >>> 30) ^^^ (x >>> 60)

/-- In particular, a mixed key matches exactly one original key, and only key zero mixes to zero. -/
theorem unmix_mix (x : UInt64) : unmixKey (mixKey x) = x := by
  simp only [unmixKey, mixKey, undo31, undo27, undo30,
    undoMul _ 10723151780598845931 3573116690164977347 (by decide),
    undoMul _ 13787848793156543929 10871156337175269513 (by decide)]

theorem mixKey_injective {a b : UInt64} (h : mixKey a = mixKey b) : a = b := by
  simpa only [unmix_mix] using congrArg unmixKey h

end Vive.Collections
