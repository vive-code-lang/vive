-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Blocks

/-!
The emitted scan bundle contains a C macro alias and one or more
workers. The forward worker may have an optimized prefix before its
ordinary loop test.
-/
namespace Vive.C.Views.Search

structure Kernel where
  alias : String
  entry : String
  functions : List Views.Worker
  optimized : Option (List Views.Worker)
  deriving DecidableEq, Repr

def Kernel.workers (k : Kernel) (fast : Bool) :=
  if fast then k.optimized.getD k.functions else k.functions

def known (name : String) := name.startsWith "vv_rt_scan_byte_find_" || name.startsWith "vv_rt_scan_byte_rfind_"

end Vive.C.Views.Search
