-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.PatternSteps

namespace Vive.Core.TableScans

/-- A literal table worker, at any declared width. -/
structure Lookup (p : CheckedProc) where
  table : WordTable
  ordinary : p.decl.nativeLeaf = none
  yes : Nat
  no : Nat
  load : p.code[0]? = some (.step (.lookup 0 table) yes no)
  hit : p.code[yes]? = some (.ret true)
  miss : p.code[no]? = some (.ret false)

def lookup? (p : CheckedProc) : Option (Lookup p) := do
  let [slot] := p.decl.args | none
  guard (slot.live && slot.ty == .word && p.code.size == 3 && p.decl.tabulate.isNone)
  let ⟨.step (.lookup 0 table) yes no, load⟩ ← p.instruction? 0 | none
  let ⟨.ret true, hit⟩ ← p.instruction? yes | none
  let ⟨.ret false, miss⟩ ← p.instruction? no | none
  match ordinary : p.decl.nativeLeaf with
  | none => return ⟨table,ordinary,yes,no,load,hit,miss⟩
  | some _ => none

/-- Fold a pure in-place table read when the caller already knows its
    input. Refusal preserves the slot, just as the checked lookup does. -/
def constantRead? (p : CheckedProc) (table : WordTable) (pc : Nat)
    (args : List Nat) (yes no : Nat) : Option Instr := do
  let [dst] := args | none
  let .literal index ← p.graph.valueAt? pc dst | none
  return match table.words[index.toNat]? with
    | some value => .step (.set dst (.lit value)) yes yes
    | none => .jump no

end Vive.Core.TableScans
