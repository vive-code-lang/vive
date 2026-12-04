-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Instruction
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Directive

/-! An attached label belongs to the same source word as its
    colon and can appear with or without an instruction. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageProc
open Vive.Source (statement)
open scoped CoreSyntax.StorageOp

def Row (g : Grammar.Rules) (ws : List String) :=
  (∀ n ∈ (statement ws).1.toList, Header.Name n) ∧ ((statement ws).2 = [] ∨ Operation g (statement ws).2)

instance : Decidable (Row g ws) := by unfold Row; infer_instance

theorem Link.row (s : Link g) (h : Row g ws) : Written g (.ref "storage-line") (printed ws) := by
  have valid : ∀ n, (statement ws).1 = some n → Header.Name n := fun n m => h.1 n (by simp [m])
  have next := h.2.imp_right (fun op_ => s.op op_)
  exact Written.ref (s.forms "storage-line" StorageProc.row (by simp [shapes]))
    (Ordinary.labeled valid next)

end ViveProofs.CoreSyntax.Ebnf.StorageProc
