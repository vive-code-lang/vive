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
  let mut row := words.map fun word => word.toUInt32.toBitVec
  let mut result := Array.emptyWithCapacity (width * 256)
  for _ in [:width] do
    result := result ++ row.map (fun word => word.toNat.toUInt64)
    row := row.map fun word => step table word 0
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
