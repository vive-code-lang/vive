-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.LinearByteFold

inductive Source where
  | call (name : String)
  | literal (table : WordTable)

inductive Exit where
  | complete (target : Nat)
  | replay

structure Loop where
  head : Nat
  view : Nat
  index : Nat
  state : Nat
  bound : Arg
  source : Source
  exit : Exit

/-- Bytes consumed by one table-driven group. -/
def width := 16

abbrev Kernel := Array UInt64

structure Plan extends Loop where
  kernel : Kernel
  maxStop : UInt64 := 0xffffffffffffffff

end Vive.Core.LinearByteFold
