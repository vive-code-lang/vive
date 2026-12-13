-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Tables.Reference
import ViveProofs.CoreSyntax.Composition.Rows

/-! Each active row below the table header is indented.
    The header may request an additional offset table. -/
namespace ViveProofs.CoreSyntax.Composition
open Ebnf (Accepts)

def TableRows (xs : List String) := ∀ ws ∈ xs.map (words false), Ebnf.Tables.Row ws

instance : Decidable (TableRows xs) := inferInstanceAs (Decidable (∀ ws ∈ _, Ebnf.Tables.Row ws))

def TableBlock (cg : Grammar.Rules) (hd : String) (xs : List String) :=
  Accepts cg (.ref "table-header") (words false hd) ∧
    (∀ line ∈ active false xs, line.toSubstring.front.isWhitespace = true) ∧ TableRows (active false xs)

instance : Decidable (TableBlock cg hd xs) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem TableBlock.original (r : Ebnf.Reference md) (h : TableBlock r.rules hd xs) :
    (∀ line ∈ active false xs, line.toSubstring.front.isWhitespace = true) ∧
      Accepts r.rules (.ref "storage-table")
        (words false hd ++ Ebnf.Tables.content ((active false xs).map (words false))) :=
  ⟨h.2.1,r.tableRules.table_iff.mpr ⟨_,_,⟨h.1,h.2.2⟩,rfl⟩⟩

end ViveProofs.CoreSyntax.Composition
