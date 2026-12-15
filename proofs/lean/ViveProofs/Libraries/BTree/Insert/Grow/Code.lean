-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Vacancy.Words

namespace ViveProofs.Libraries.BTree.Insert.Grow

open Vive.Core Reference Library IndexedSort

def code (words : String) : List Instr :=
  [.step (.cmp .le (.reg 3) (.lit 9223372036854775807)) 1 8,
   .step (.bin .mul 5 (.reg 3) (.lit 2)) 2 2,
   .step (.select .lt 4 (.reg 5) (.lit 4) (.lit 4) (.reg 5)) 3 3,
   .step (.call words [] [4, 6] []) 4 8,
   .step (.reserve 0 (.reg 6)) 5 8,
   .step (.reserve 1 (.reg 4)) 6 8,
   .step (.reserve 2 (.reg 4)) 7 8,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) :=
  Delegate p q code 3 (Vacancy.Words.Counter p)

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) :=
  delegate p q 3 code 3 (Vacancy.Words.count.certify? p)

end ViveProofs.Libraries.BTree.Insert.Grow
