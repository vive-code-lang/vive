-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History
import Vive.Compiler.Correspondence.Tasks.Ordinary
import Vive.Compiler.Correspondence.Equality
import Vive.Compiler.ProofReport.Claims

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
  ProofReport.proved ["Vive.Compiler.Correspondence.Tasks.History.scheduled",
    "Vive.Compiler.Correspondence.Tasks.History.hosted_run",
    "Vive.Compiler.Correspondence.Tasks.History.executed",
    "Vive.Compiler.Correspondence.Tasks.History.Receipt.values",
    "Vive.Compiler.Correspondence.Tasks.History.Receipt.refused",
    "Vive.Compiler.Correspondence.Tasks.History.Receipt.declined",
    "Vive.Compiler.Correspondence.Tasks.Observe.Certificate.declines"]
    ["Every ordinary completion of the Reference scheduler has a lexical account of its actual launches, denials and replies, including hosted runs with per-visit admission",
     "Each issued worker starts with its authored scalars and byte range. Its ordered subtrace records the actual task states and worlds at its address",
     "When all jobs return values, the parent receives their payloads and continues with the original byte descriptor. Returned error constructors are values",
     "A worker refusal takes precedence over a nested denial. Otherwise a denied launch identifies a successful prefix of workers and the parent publishes the canonical Err(0)",
     "When all launches are disabled after valid bounds checks, one concrete schedule returns Err(0) with the original descriptor and memory"]
    ["Resolved Surface declaration, lexical origins and result ABI layouts as in sourceTaskWindows",
     "Declared frame width, one editable byte view of length below 2^64 and a word per other input"]

private def ordinaryResults :=
  ProofReport.proved ["Vive.Compiler.Correspondence.Tasks.Ordinary.runs",
    "Vive.Compiler.Correspondence.Tasks.History.Runs.scheduled",
    "Vive.Compiler.Correspondence.Tasks.History.Runs.hosted_run",
    "Vive.Compiler.Correspondence.Tasks.History.Runs.executed",
    "Vive.Compiler.Correspondence.Tasks.History.Protocol.Receipt.values",
    "Vive.Compiler.Correspondence.Tasks.History.Protocol.Receipt.refused",
    "Vive.Compiler.Correspondence.Tasks.History.Protocol.Receipt.declined"]
    ["Every ordinary completion of the selected scheduler has an account of its actual lexical workers, including hosted runs with per-visit admission",
     "A failed declared input check refuses. Each issued worker receives its authored captures, including repeated reads of the same byte descriptor, and has an ordered subtrace at its own address",
     "On success the parent continues with the returned fields in each worker's declared layout, including error constructors returned as values",
     "A worker refusal takes precedence over a nested denial. Otherwise the first denied launch follows a successful prefix and the parent publishes its canonical Err(0)"]
    ["Resolved Surface task scope, lexical origins, unsigned domains and ABI layouts",
     "Declared frame width and a word or read-only byte descriptor per input"]

def claims (c : Expression.Source) (graph : Checked) (q : CheckedProc) : List (String × JsonOutput.Value) :=
  if mutableScope c then
    let unsupported := ProofReport.unsupportedAt q.decl.name (some q.decl) none
    let (initial,final_) := match Prefix.certify c graph q.decl.name with
      | .error why => (unsupported why,unsupported why)
      | .ok launch => (windows,match Observe.certify launch with
        | .ok _ => results
        | .error why => unsupported why)
    [("sourceTaskWindows",initial),("sourceTaskResults",final_)]
  else if c.adapter?.isNone && c.fn.effects.contains "spawn" &&
      ((checkedStatements c.fn).getD #[]).any (fun stmt => !(scopes stmt).isEmpty) then
    let claim := match Ordinary.certify c graph q.decl.name with
      | .ok _ => ordinaryResults
      | .error why => ProofReport.unsupportedAt q.decl.name (some q.decl) none why
    [("sourceTaskResults",claim)]
  else []

end Vive.Compiler.Correspondence.Tasks
