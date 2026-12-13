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

end Vive.Core.Reference.Library.Digest
