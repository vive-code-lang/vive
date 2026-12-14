-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Row

/-! Flat and composed copies put the same group boundaries around the
    instance. Both markers belong to the invocation. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily)
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Surface.Frame.FamilyOutput (Buffer named beginFamily dedent copy)

namespace Output

def enclosed (line : Nat) (f : DeclarationFamily) (body : List ExpandedRow) :=
  ([beginFamily line f] ++ body) ++ [dedent line]

def Named (u : Use) (site : Vive.Surface.Frame.FamilyInstance) (rows : List ExpandedRow) :=
  ∃ body, Instance u "" (some site) body ∧ rows = enclosed site.line u.family body

private theorem instance_iff {u : Use} :
    copy (fun i => u.family.expandRow i u.bindings "" u.keys u.privateRoots (some line)) 0 u.family.body.size s = .ok t ↔ ∃ body, Instance u "" (some line) body ∧ Flow s body t :=
  copy_iff named_row

theorem named_iff : named u line s = .ok t ↔ ∃ rows, Named u line rows ∧ Flow s rows t :=
  enclosed_iff instance_iff

end Output

end ViveProofs.Parser.Family
