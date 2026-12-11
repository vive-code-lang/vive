-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core.FiniteFma

/-- The source loop advances both byte cursors by one group before decreasing
    its remaining count. The floats follow the byte offsets in the helper,
    independently of the order of its formal parameters. -/
structure Row where
  name : String
  head : Nat
  back : Nat
  finish : Nat
  left : Nat
  right : Nat
  first : Nat
  second : Nat
  count : Nat
  accumulators : List Nat

structure Caller where
  name : String
  left : Nat
  right : Nat
  bound : Nat
  calls : List (Nat × String)

structure Plan where
  rows : List Row := []
  callers : List Caller := []

end Vive.Core.FiniteFma
