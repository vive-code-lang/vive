-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.BitMask

/-- Pack the predicate at `start + i` into bit `i`, with zero padding past the array. -/
@[inline] def wordOf (xs : Array α) (p : α → Bool) (start : Nat) : UInt64 :=
  xs.foldr (fun x bits => bits <<< 1 ||| (if p x then 1 else 0)) 0 (start + 64) start

end Vive.BitMask
