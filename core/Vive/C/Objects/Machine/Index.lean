-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Blocks

namespace Vive.C.Objects.Machine
private def parseWith (reg : Declarations.Registry) (refs : References) (text : String) :=
  (Parser.worker text).map (build reg refs)

abbrev Index (u : TranslationUnit) :=
  Scalar.DefinitionIndex (parseWith (Declarations.registry u.declarations) (references u.declarations)) u.definitions

def Index.prepare (u : TranslationUnit) : Index u :=
  Scalar.DefinitionIndex.prepare _ u.definitions

def Index.resolve (t : Index u) (symbol : String) := t.get (·.worker.name) symbol

private theorem select (reg : Declarations.Registry) (refs : References) (xs : List String) :
    (xs.findSome? fun text => (parseWith reg refs text).filter (·.worker.name == sym)) =
    (xs.findSome? fun text => (Parser.worker text).filter (·.name == sym)).map (build reg refs) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    cases h : Parser.worker t with
    | none => simpa [parseWith,h] using ih
    | some w =>
      cases hn : w.name == sym <;> simp_all [parseWith,build,Option.filter]

/-- Lookup in the table of parsed C functions agrees with interpreting
    the original text at each invocation, including missing symbols. -/
theorem Index.exact (t : Index u) : t.resolve = parse u := by
  funext sym
  rw [Index.resolve,parse,locate,Scalar.DefinitionIndex.first,Scalar.DefinitionIndex.first,select]

end Vive.C.Objects.Machine
