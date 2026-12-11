-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result
import Vive.Identifier

namespace Vive.Core.Native.HostABI

private def stem := "vive_"

/-- Raw providers cannot declare the C entry point. Frame units also
    reserve ordinary identifiers from runtime.h, including observer builds. -/
def runtimeSymbol (name : String) (frameRuntime : Bool) : Bool :=
  let runtime := ["procedure", "ctz", "copy", "init", "dispose", "allocate", "grow", "release",
    "forget_saved", "save", "restore", "init_private", "reserve_private", "init_private_at", "pair_first",
    "issue", "retire", "heap_enabled", "allocation_allowed", "allocation_policy",
    "swap_banks", "copy_cells", "record_receipt", "collect_receipts", "fork", "blocking_fork", "parallel",
    "branch", "cancel", "ack", "delivered", "channel_io_ok", "config", "report_rows", "report"]
  name == "main" || (frameRuntime && name.startsWith stem && runtime.contains (name.drop stem.length))

def checkSymbol (symbol : String) (runtimeLinked : Bool) : Result Unit := do
  unless symbol.startsWith stem && symbol != stem && Identifier.valid symbol do
    throw "export symbol must be an ASCII C identifier starting with 'vive_'"
  if runtimeSymbol symbol runtimeLinked then
    throw s!"export symbol '{symbol}' is reserved by the native runtime"

end Vive.Core.Native.HostABI
