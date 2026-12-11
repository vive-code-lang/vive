-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results
import Vive.Compiler.Correspondence.Catalog

/-! Recover layout hints from the retained Surface declarations.
The contracts and the public result proof are checked independently
on the actual selected graph. -/
namespace Vive.Compiler.ValueABI.Results
open Core

def fromCatalog (catalog : Correspondence.Catalog) : Hints := fun name => do
  let some (.value s) ← catalog name | throw "missing retained value signature"
  return Schema.ofSignature (← signature s.types s.fn)

structure Witness (g : Checked) (root : String) (sig : Signature env fn) where
  proc : CheckedProc
  selected : g.findProc? root = some proc
  result : Returns g sig proc

theorem Witness.returns (w : Witness g root sig) (found : g.findProc? root = some q) : Returns g sig q :=
  Option.some.inj (w.selected.symm.trans found) ▸ w.result

def read (g : Checked) (root : String) (sig : Signature env fn) (hints : Hints) :
    Verdict (Witness g root sig) := do
  match h : g.findProc? root with
  | none => throw ⟨none,"missing selected worker"⟩
  | some q =>
    let checks ← preflight sig q
    let ok ← postflight g checks (contracts g root hints)
    return ⟨q,h,ok.down⟩

end Vive.Compiler.ValueABI.Results
