-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Prefix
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

def claims (c : Expression.Source) (graph : Checked) (q : CheckedProc) : List (String × JsonOutput.Value) :=
  if mutableScope c then
    let status := match Prefix.certify c graph q.decl.name with
      | .error reason => ProofReport.unsupportedAt q.decl.name (some q.decl) none reason
      | .ok _ =>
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
    [("sourceTaskWindows",status)]
  else []

end Vive.Compiler.Correspondence.Tasks
