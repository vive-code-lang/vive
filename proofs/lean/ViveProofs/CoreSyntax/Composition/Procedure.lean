-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Reference
import ViveProofs.CoreSyntax.Composition.Rows

/-! Explicit procedure intervals retain the original header, each
    active body row, and an end marker on its own physical line. -/
namespace ViveProofs.CoreSyntax.Composition
open Ebnf (Reference)
open Ebnf.StorageProc (Contents)

def procedureRows (cg : Grammar.Rules) (ys : List String) := Contents cg (ys.map (words false))

def ProcedureBlock (cg : Grammar.Rules) (hd : String) (xs : List String) :=
  Ebnf.StorageProc.Head (words false hd) ∧ Ended false xs (procedureRows cg)

instance : Decidable (ProcedureBlock cg hd xs) :=
  letI := ended false xs (procedureRows cg) (fun _ => inferInstanceAs (Decidable (Contents _ _)))
  inferInstanceAs (Decidable (_ ∧ _))

theorem ProcedureBlock.original (r : Reference md) (h : ProcedureBlock r.rules hd xs) :
    ∃ ys last, active false xs = ys ++ [last] ∧ words false last = ["end"] ∧
      Ebnf.StorageProc.Block r.rules (words false hd) (ys.map (words false)) := by
  obtain ⟨start,ys,last,rows,end_,contents⟩ := h
  exact ⟨ys,last,rows,end_,r.procedureRules.block_iff.mp ⟨start,contents⟩⟩

end ViveProofs.CoreSyntax.Composition
