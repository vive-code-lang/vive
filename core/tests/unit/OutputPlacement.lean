-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.OutputPlacement
import Vive.Core.SSA.Build

open Vive.Core

-- Reversing the arguments puts the helper's last write in the first result.
-- Its other result is read again and must stay staged.
#guard Id.run do
  let output := fun name => ({name, ty := .word} : Slot)
  let root := {(default : Proc) with name := "root", args := [output "x", output "y"], yes := ["x","y"]}
  let helper := {root with name := "copy"}
  let call := CheckedProc.ofCode root #[.step (.call "copy" [] [1,0] []) 1 1, .ret true]
    (calls := SSA.signatures [helper])
  let copy := CheckedProc.ofCode helper #[.step (.set 0 (.lit 3)) 1 1, .step (.set 1 (.reg 0)) 2 2, .ret true]
  let p : Checked := {records := [], procs := [call,copy]}
  return OutputPlacement.select p "root" == [0]

-- A disposer previously visited with a vacant result can observe a later
-- write even when the result itself never crosses the call boundary.
private def disposal (writeEarly : Bool) : List Nat :=
  let owner := fun name => ({name, ty := .owner, live := true} : Slot)
  let root := {(default : Proc) with
    name := "root", yes := ["x"]
    args := [owner "a", owner "b", {name := "x", ty := .word}]}
  let helper := {(default : Proc) with name := "dispose", args := [owner "value"]}
  let drop := CheckedProc.ofCode helper #[.step (.drop 0) 1 1, .ret true]
  let write : Op := .set 2 (.lit 5)
  let second : Op := .call "dispose" [] [1] []
  let (a,b) := if writeEarly then (write,second) else (second,write)
  let call := CheckedProc.ofCode root #[.step (.call "dispose" [] [0] []) 1 1, .step a 2 2, .step b 3 3, .ret true]
    (calls := SSA.signatures [helper])
  OutputPlacement.select {records := [], procs := [call,drop]} "root"

#guard disposal false == [2]
#guard disposal true == []
