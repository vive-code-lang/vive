-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Blocks

/-!
The emitted scan bundle contains a C macro alias and one or more
workers. The forward worker may have an optimized prefix before its
ordinary loop test.
-/
namespace Vive.C.Views.Search

structure Fast where
  label : String
  limit : String
  data : String
  index : String
  seek : String
  last : String
  deriving DecidableEq, Repr

structure Function where
  worker : Views.Worker
  fast : Option Fast := none
  deriving DecidableEq, Repr

structure Kernel where
  alias : String
  entry : String
  functions : List Function
  deriving DecidableEq, Repr

def Kernel.find? (k : Kernel) (name : String) := k.functions.find? (fun f => f.worker.name == name)

def known (name : String) := name.startsWith "vv_rt_scan_byte_find_" || name.startsWith "vv_rt_scan_byte_rfind_"

end Vive.C.Views.Search
