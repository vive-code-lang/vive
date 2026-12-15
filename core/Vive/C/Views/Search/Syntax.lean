-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.MemberNames
import Vive.C.Views.Worker.Blocks

/-!
Each scan bundle has an entry and may call other workers. The forward worker may have an optimized prefix before its
ordinary loop test.
-/
namespace Vive.C.Views.Search

structure Kernel where
  entry : String
  functions : List Views.Worker
  optimized : Option (List Views.Worker)
  deriving DecidableEq, Repr

def Kernel.workers (k : Kernel) (fast : Bool) :=
  if fast then k.optimized.getD k.functions else k.functions

def known (name : String) :=
  let name := unscoped name
  name.startsWith "vv_rt_scan_byte_find_" || name.startsWith "vv_rt_scan_byte_rfind_"

end Vive.C.Views.Search
