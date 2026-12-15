-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.LinearByteFold.Recipe
import Vive.Core.Optimize.LinearByteFold.Recurrence

namespace Vive.Core
namespace LinearByteFold

def Kernel.ofWords? (words : Array UInt64) : Option Kernel := do
  guard (words.size == 256 && words.all (· ≤ 0xffffffff))
  let table : Table := fun byte => words[byte.toNat]!.toUInt32.toBitVec
  let _ ← certify? table
  -- Row j contains the contribution of a byte with j bytes to its right.
  -- Advancing entry i writes the same byte in the next row at i+256.
  let mut result := Array.emptyWithCapacity (width * 256) ++ words
  for i in [:(width - 1) * 256] do
    let next := step table result[i]!.toUInt32.toBitVec 0
    result := result.push next.toNat.toUInt64
  return result

end LinearByteFold

/-- The emitter reads the words. A linear byte fold can force their
    certified kernel without evaluating the initializer again. -/
structure TableRows where
  private mk ::
  words : Array UInt64
  kernel : Thunk (Option LinearByteFold.Kernel)
  valid : kernel.get = LinearByteFold.Kernel.ofWords? words

def TableRows.ofWords (words : Array UInt64) : TableRows :=
  ⟨words, Thunk.mk fun _ => LinearByteFold.Kernel.ofWords? words, rfl⟩

/-- The name identifies a concrete procedure in the requesting export. -/
abbrev TableReader := String → TableSpec → Result TableRows

end Vive.Core
