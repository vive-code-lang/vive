-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Observe
import Vive.Compiler.Correspondence.Equality
import Vive.Compiler.ProofReport

namespace Vive.Compiler.Correspondence.Tasks
open Core
open Surface.Concurrency (checkedStatements scopes scope partition?)

private def mutableScope (c : Expression.Source) : Bool :=
  c.fn.effects.contains "spawn" && ((checkedStatements c.fn).getD #[]).any fun stmt =>
    (scopes stmt).any fun (group,body) => match scope c.fn.path group body with
      | .ok parsed => (partition? parsed).isSome
      | .error _ => false

private def windows :=
  ProofReport.proved ["Vive.Compiler.Correspondence.Tasks.Prefix.Certificate.dispatch",
    "Vive.Compiler.Correspondence.Tasks.Prefix.Plan.fits_iff",
    "Vive.Compiler.Correspondence.Tasks.Prefix.bounds_iff",
    "Vive.Compiler.Correspondence.Tasks.Partition.Represents.interval"]
    ["The selected caller tests the declared input and extent domains and each authored window in lexical order",
     "On a failed check the caller returns false before dispatch with the original world",
     "When the checks pass, one Reference schedule starts all children and the optional foreground before running their bodies",
     "Each worker receives its specified byte range and scalar arguments. Every byte of the parent belongs to exactly one worker, with memory preserved through launch"]
    ["Resolved Surface declaration, lexical origins, nominal domains and ABI layouts",
     "Declared frame width, one editable byte view of length below 2^64 and a word per other input",
     "The Reference scheduler permits parallel launch and visits the left continuation first"]

private def results :=
  ProofReport.proved ["Vive.Compiler.Correspondence.Tasks.Reply.Projection.receives",
    "Vive.Compiler.Correspondence.Tasks.Reply.Reports.outcome",
    "Vive.Compiler.Correspondence.Tasks.Observe.Observer.receives",
    "Vive.Compiler.Correspondence.Tasks.Observe.Certificate.declines"]
    ["At each ready join, the helper forwards both groups of returned values or propagates refusal and restores the parent byte descriptor",
     "A worker refusal takes precedence over a nested launch denial. Result constructors carried in a successful worker return are payloads",
     "When the helper returns its status and the root, the caller continues with all values, refuses, or publishes the canonical Err(0)",
     "With valid inputs and launch permission denied, a Reference schedule from the selected entry returns Err(0) with its original descriptor and memory"]
    ["The sourceTaskWindows input shape, lexical domain and window checks, and declared parent result layout",
     "For local join projections, an unstarted gate or both ordinary worker returns with empty grants at the parked dispatcher"]

def claims (c : Expression.Source) (graph : Checked) (q : CheckedProc) : List (String × JsonOutput.Value) :=
  if mutableScope c then
    let unsupported := ProofReport.unsupportedAt q.decl.name (some q.decl) none
    let (initial,final_) := match Prefix.certify c graph q.decl.name with
      | .error why => (unsupported why,unsupported why)
      | .ok launch => (windows,match Observe.certify launch with
        | .ok _ => results
        | .error why => unsupported why)
    [("sourceTaskWindows",initial),("sourceTaskResults",final_)]
  else []

end Vive.Compiler.Correspondence.Tasks
