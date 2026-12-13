-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.WordHash
import Vive.Core.Reference.Library.Adapter.Formula

/-! The length and elements of a structural key feed the same seeded
    word fold. The symbolic reader follows the final mixing steps. -/
namespace Vive.Core.Reference.Library.Digest
open Adapter

def seed : UInt64 := 14695981039346656037
def update (state item : UInt64) := (state ^^^ item)*1099511628211

def finish (x : Formula A) :=
  let x := Formula.binary .mul (x ^^^ (x >>> 30)) 13787848793156543929
  let x := Formula.binary .mul (x ^^^ (x >>> 27)) 10723151780598845931
  x ^^^ (x >>> 31)

theorem bucket_lt (hash : UInt64) (fit : n<2^64) (nz : 0<n) : (hash &&& (n.toUInt64-1)).toNat<n := by
  have dec : n.toUInt64-1=(n-1).toUInt64 := (UInt64.ofNat_sub nz).symm
  rw [dec,UInt64.toNat_and,UInt64.toNat_ofNat_of_lt' (show n-1<2^64 by omega)]
  exact Nat.lt_of_le_of_lt (Nat.and_le_right ..) (by omega)

end Vive.Core.Reference.Library.Digest
