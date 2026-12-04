-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Tables.Reference
import ViveProofs.CoreSyntax.Composition.Rows

/-! A table interval starts at its own physical header and ends
    with the written closing marker. The header may request an
    additional offset table. -/
namespace ViveProofs.CoreSyntax.Composition
open Ebnf (Accepts)

def TableRows (xs : List String) := ∀ ws ∈ xs.map (words false), Ebnf.Tables.Row ws

instance : Decidable (TableRows xs) := inferInstanceAs (Decidable (∀ ws ∈ _, Ebnf.Tables.Row ws))

def TableBlock (cg : Grammar.Rules) (hd : String) (xs : List String) :=
  Accepts cg (.ref "table-header") (words false hd) ∧ Ended false xs TableRows

instance : Decidable (TableBlock cg hd xs) :=
  letI := ended false xs TableRows (fun _ => inferInstance)
  inferInstanceAs (Decidable (_ ∧ _))

theorem TableBlock.original (r : Ebnf.Reference md) (h : TableBlock r.rules hd xs) :
    ∃ ys last, active false xs = ys ++ [last] ∧ words false last = ["end"] ∧
      Accepts r.rules (.ref "storage-table") (words false hd ++ Ebnf.Tables.content (ys.map (words false))) := by
  obtain ⟨head,ys,last,e,mark,rows_⟩ := h
  exact ⟨ys,last,e,mark,r.tableRules.table_iff.mpr ⟨_,_,⟨head,rows_⟩,rfl⟩⟩

end ViveProofs.CoreSyntax.Composition
