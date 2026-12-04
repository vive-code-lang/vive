-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Blocks

namespace Vive.C.Objects.Machine
abbrev Index (u : TranslationUnit) :=
  Scalar.DefinitionIndex (parseWith (support u.declarations)) u.definitions

def Index.prepare (u : TranslationUnit) : Index u :=
  Scalar.DefinitionIndex.prepare _ u.definitions

def Index.resolve (t : Index u) (symbol : String) := t.get (·.worker.name) symbol

/-- Lookup in the table of parsed C functions agrees with interpreting
    the original text at each invocation, including missing symbols. -/
theorem Index.exact (t : Index u) : t.resolve = parse u :=
  funext fun name => t.first (·.worker.name) name

theorem definition (found : parse u sym = some code) :
    ∃ text ∈ u.definitions, Parser.typedWorker text = some (code.signed,code.worker) ∧ code.worker.name = sym ∧
      build (support u.declarations) code.signed code.worker = code := by
  let index := Index.prepare u
  rw [←index.exact] at found
  obtain ⟨⟨text,c⟩,hit,rfl⟩ := Option.map_eq_some'.mp found
  obtain ⟨member,read,named⟩ := index.selected hit
  obtain ⟨⟨signed,w⟩,body,rfl⟩ := Option.map_eq_some'.mp read
  exact ⟨text,member,body,named,rfl⟩

end Vive.C.Objects.Machine
