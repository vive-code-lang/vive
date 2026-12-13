-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Header
import ViveProofs.CoreSyntax.File.Source

/-! Header recognition calls the same signature and generic-name
    readers as the physical frontend. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageProc
open Vive.Core (declaredProc)
open Vive.Source (Declaration visibleHeader)

def Head (ws : List String) := ∃ p n, Start (visibleHeader ws) p n

theorem head_iff (d : Declaration) (authored : d.header.words = visibleHeader ws) :
    d.words.head? = some "proc" ∧ (d.parseProcedure >>= fun p => declaredProc p.name).isOk ↔ Head ws := by
  rw [isOk_iff]
  simp only [Header.bind_iff,Head,←authored,←start_iff d]
  exact ⟨fun ⟨op,n,p,read,name⟩ => ⟨p,n,op,read,name⟩,fun ⟨p,n,op,read,name⟩ => ⟨op,n,p,read,name⟩⟩

instance : Decidable (Head ws) := by
  let d := File.header {number := 1, content := .text (visibleHeader ws)}
  exact decidable_of_iff _ (head_iff d rfl)

end ViveProofs.CoreSyntax.Ebnf.StorageProc
