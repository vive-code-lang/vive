-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Types
import Vive.Source.Clauses

namespace Vive.Source

def Formal.render (f : Formal) :=
  f.name ++ (if f.live then ":" else "?:") ++ f.type.getD "vacant"

/-- Render the physical frame alongside a generated procedure. Its structured
    signature also keeps the source permissions, defaults and result order. -/
def Signature.render (sig : Signature) : List String :=
  let inputs := sig.entry.flatMap fun
    | .slot f => (if f.byValue then ["val"] else []) ++ [f.render]
    | f => [f.entryToken]
  let exit := fun (e : Exit) => if e.inheritEntry then "=" :: e.fields else e.fields
  let ok := exit sig.ok
  -- A bare `err` ends the success clause of a physical header.
  let ok := if ok.contains "err" then
    let ty := (sig.formals.find? (·.name == "err")).bind (·.type) <|> sig.resultType "err"
    ok.replace "err" ("err:" ++ ty.getD "word")
  else ok
  Signature.words inputs ok (exit sig.err)

end Vive.Source
