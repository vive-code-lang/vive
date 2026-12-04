-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Reference
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Block

/-! Check a complete stored procedure through the clause and
    instruction readers of the linked grammar. -/
namespace ViveProofs.CoreSyntax.Ebnf.Reference
open Vive.Core (Result)

def procedureRules (r : Reference md) : StorageProc.Link r.rules := ⟨r.procedures,r.methods,r.valueRules⟩

def readStorageProcedure (r : Reference md) (hd : List String) (xs : List (List String)) :
    Result (PLift (StorageProc.Block r.rules hd xs)) :=
  if h : StorageProc.Form r.rules hd xs then .ok ⟨r.procedureRules.block_iff.mp h⟩
  else .error "expected a typed procedure header and body"

theorem storageProcedure_iff (r : Reference md) :
    (r.readStorageProcedure hd xs).isOk ↔ StorageProc.Block r.rules hd xs := by
  refine Iff.trans ?_ r.procedureRules.block_iff
  unfold readStorageProcedure
  split <;> simp_all [Except.isOk,Except.toBool]

end ViveProofs.CoreSyntax.Ebnf.Reference
