import Vive.Std.Sha1
import Vive.Std.Sha256
import Vive.Core.Optimize.BoundedCopy
import Vive.Core.Native.Module

/-! The checked word circuits supplied by the standard library and the C interfaces they implement. -/
namespace Vive.Core.Native.WordBlocks

structure Symbols where
  family : String
  includeFile : String
  attempt : String
  block : String
  deriving BEq

/-- This target accepts a table and a run of disjoint input blocks. Its schedule
    occupies the tail of the caller's observable context. -/
structure StreamPlan where
  symbols : Symbols
  constants : Array UInt64
  table : String
  start : UInt64
  stop : UInt64

inductive Plan where
  | resident (symbols : Symbols) (extent : UInt64)
  | stream (plan : StreamPlan)

def Plan.stream? : Plan → Option StreamPlan
  | .resident .. => none
  | .stream plan => some plan

def find? (module : Module) (proc : CheckedProc)
    (helper : String → String) : Option Plan := do
  let loads := WordCircuit.initialWordLoads proc
  if Vive.Std.Sha1.isCompression module.graph proc loads then
    return .resident ⟨"SHA1", "vive_sha1_block.h", helper "sha1_try", helper "sha1_block"⟩ Vive.Std.Sha1.layout.byteCount
  let constants ← Vive.Std.Sha256.find? module.graph proc loads
  let (start, stop) := Vive.Std.Sha256.layout.scheduleBytes
  let symbols := Symbols.mk "SHA256" "vive_sha256_block.h" (helper "sha256_try") (helper "sha256_block")
  let table := helper ("sha256_k_" ++ toString (module.names.idxOf proc.decl.name))
  return .stream ⟨symbols, constants, table, start, stop⟩

/-- Only the table-backed kernel implements the external-input convention.
    The resident kernel still runs from the ordinary checked call edge. -/
def streamAt? {p : CheckedProc} (kernels : List (String × StreamPlan))
    (site : BoundedCopy.Site p) : Option (Nat × StreamPlan) := do
  let call ← BoundedCopy.blockCall? site
  let plan ← kernels.lookup call.callee
  guard (call.start == plan.start && call.stop == plan.stop)
  return (site.head, plan)

end Vive.Core.Native.WordBlocks
