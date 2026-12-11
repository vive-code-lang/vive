-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import tests.integration.tooling.SurfacePrograms
import tests.integration.tooling.Correspondence
import tests.integration.tooling.Linking
import tests.integration.tooling.NativeTransfers

def main : List String → IO Unit
  | [] => ProgramTests.programs
  | ["correspondence"] => ProgramTests.correspondence
  | ["linking"] => ProgramTests.linking
  | ["transfers"] => ProgramTests.transfers
  | _ => throw (IO.userError "usage: surfacePrograms [correspondence | linking | transfers]")
