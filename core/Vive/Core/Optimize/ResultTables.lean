-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ResultTables.Check

namespace Vive.Core.ResultTables

structure Selection (q : CheckedProc) (pc : Nat) where
  table : Plan
  exact : Claim q pc table

abbrev Index (q : CheckedProc) := Std.DHashMap Nat (Selection q)

def plan (q : CheckedProc) : Index q := Id.run do
  let mut out : Index q := {}
  for run in runs q do
    let some t := propose? run | continue
    if let some ok := checked? q run.pc t then out := out.insert run.pc ⟨t,ok.down⟩
  return out

end Vive.Core.ResultTables
