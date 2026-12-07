-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ResultTables.Check

namespace Vive.Core.ResultTables

structure Selection (q : CheckedProc) (pc : Nat) where
  table : Plan
  exact : Claim q pc table

abbrev Index (q : CheckedProc) := Std.DHashMap Nat (Selection q)

def plan (q : CheckedProc) : Index q := Id.run do
  let mut out : Index q := {}
  for (pc,rows) in runs q do
    let some t := propose? rows | continue
    if let some ok := checked? q pc t then out := out.insert pc ⟨t,ok.down⟩
  return out

end Vive.Core.ResultTables
