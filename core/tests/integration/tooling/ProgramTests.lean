-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import tooling.SurfacePrograms
import tooling.Correspondence
import tooling.Linking
import tooling.NativeTransfers

def main : List String → IO Unit
  | [] => ProgramTests.programs
  | ["correspondence"] => ProgramTests.correspondence
  | ["linking"] => ProgramTests.linking
  | ["transfers"] => ProgramTests.transfers
  | _ => throw (IO.userError "usage: surfacePrograms [correspondence | linking | transfers]")
