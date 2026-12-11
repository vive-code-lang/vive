-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Modes
import Vive.Source.Clauses

namespace Vive.Source

def Formal.render (f : Formal) :=
  f.name ++ (if f.live then ":" else "?:") ++ f.type.getD "vacant"

/-- Alongside a logical declaration, the structured signature carries
    its access requirements. Standalone physical text spells them out. -/
def Signature.render (sig : Signature) (physical := sig.logical.isNone) : List String :=
  let typed := physical && sig.hasReads
  let inputs := sig.entry.flatMap fun
    | .slot f =>
      let mode := if !typed && f.mode == .read then .place else f.mode
      mode.words f.render
    | f => [f.entryToken]
  let exit := fun (e : Exit) => if e.inheritEntry then "=" :: e.fields else e.fields
  let ok := exit sig.ok
  -- A bare `err` ends the success clause of a physical header.
  let ok := if ok.contains "err" then
    let ty := (sig.formals.find? (·.name == "err")).bind (·.type) <|> sig.resultType "err"
    ok.replace "err" ("err:" ++ ty.getD "word")
  else ok
  Signature.words inputs ok (exit sig.err) typed

end Vive.Source
