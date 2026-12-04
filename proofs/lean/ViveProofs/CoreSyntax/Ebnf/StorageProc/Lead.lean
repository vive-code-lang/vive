-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Header
import ViveProofs.CoreSyntax.File.Source

/-! Header recognition calls the same signature and generic-name
    readers as the physical frontend. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageProc
open Vive.Core (declaredProc)
open Vive.Source (Declaration)

def Head (ws : List String) := ∃ p n, Start ws p n

theorem head_iff (d : Declaration) :
    d.words.head? = some "proc" ∧ (d.parseProcedure >>= fun p => declaredProc p.name).isOk ↔ Head d.header.words := by
  rw [isOk_iff]
  simp only [Header.bind_iff,Head,←start_iff d]
  exact ⟨fun ⟨op,n,p,read,name⟩ => ⟨p,n,op,read,name⟩,fun ⟨p,n,op,read,name⟩ => ⟨op,n,p,read,name⟩⟩

instance : Decidable (Head ws) := by
  let d := File.header {number := 1, content := .text ws}
  exact decidable_of_iff _ (head_iff d)

end ViveProofs.CoreSyntax.Ebnf.StorageProc
