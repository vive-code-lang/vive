-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

/-- A wrapper and the selected callee implementing its operation. -/
structure Delegate (p : Checked) (q : CheckedProc) (code : String → List Instr) (locals : Nat)
    (Contract : CheckedProc → Type) where
  target : Target p
  body : Body q (code target.name) locals
  inner : Contract target.proc

def delegate (p : Checked) (q : CheckedProc) (pc : Nat) (code : String → List Instr) (locals : Nat)
    (read_ : ∀ q, Option (Contract q)) : Option (Delegate p q code locals Contract) := do
  let t ← target p q pc
  return ⟨t,(← body? q (code t.name) locals).down,← read_ t.proc⟩

end ViveProofs.Libraries.BTree
