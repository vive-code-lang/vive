import Vive.Std.Sha1
import Vive.Std.Sha256

/-! The checked word circuits supplied by the standard library and the C interfaces they implement. -/
namespace Vive.Std.WordBlocks

open Vive.Values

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

def find? (p : Checked) (proc : CheckedProc) (names : List String)
    (helper : String → String) : Option Plan := do
  let loads := WordCircuit.initialWordLoads proc
  if Sha1.isCompression p proc loads then
    return .resident ⟨"SHA1", "vive_sha1_block.h", helper "sha1_try", helper "sha1_block"⟩ 92
  let constants ← Sha256.find? p proc loads
  let (start, stop) := Sha256.scheduleRange
  let symbols := Symbols.mk "SHA256" "vive_sha256_block.h" (helper "sha256_try") (helper "sha256_block")
  let table := helper ("sha256_k_" ++ toString (names.idxOf proc.decl.name))
  return .stream ⟨symbols, constants, table, start, stop⟩

/-- Only the table-backed kernel implements the external-input convention.
    The resident kernel still runs from the ordinary checked call edge. -/
def streamAt? {p : CheckedProc} (kernels : List (String × StreamPlan))
    (site : BoundedCopy.Site p) : Option (Nat × StreamPlan) := do
  let call ← BoundedCopy.blockCall? site
  let plan ← kernels.lookup call.callee
  guard (call.start == plan.start && call.stop == plan.stop)
  return (site.head, plan)

end Vive.Std.WordBlocks
