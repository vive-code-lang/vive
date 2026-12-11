-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import tests.integration.checked_optimizer.Decisions
import tests.integration.checked_optimizer.Elision

def main : List String → IO Unit
  | ["decisions", file] => BoundsTests.decisions file
  | ["elision"] => BoundsTests.elision
  | _ => throw (IO.userError "usage: optimizerBounds (decisions FILE | elision)")
