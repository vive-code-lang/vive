-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Program
import Vive.LowLevelRun
import Vive.Values.Reference.WordEntry

namespace Vive.Compiler

def Program.checkExecutable (p : Program) : Frontend.Result Unit := do
  match ← p.entry "main" with
  | .partitioned code => discard <| LowLevel.checkExecutable code
  | .localSlots code => Values.Reference.checkMain code

private def run (args : List String) : Admission → Frontend.Result String
  | .partitioned p => do LowLevel.runProgram p (← LowLevel.RunOptions.parse {} args)
  | .localSlots p => Values.Reference.runEntry p args

def Program.reference (p : Program) (args : List String) : Frontend.Result String := do
  -- Protocol options describe a schedule for main. Word entries can take an
  -- explicit procedure name interspersed with the reference runner's limits.
  let name := match args with
    | name :: _ => if !name.startsWith "--" then name else
      match Values.Reference.splitRunArgs args with
      | .ok (name :: _, _) => name
      | _ => "main"
    | [] => "main"
  run args (← p.entry name)

end Vive.Compiler
