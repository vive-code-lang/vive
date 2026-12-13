-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Modes
import Vive.Source.Clauses

namespace Vive.Source

private def Formal.place (f : Formal) := if f.live then f.name else f.name ++ "?"

def Formal.render (f : Formal) := f.place ++ ":" ++ f.type.getD "vacant"

/-- End a group at a change of type or mode. A live name such as
    `read` needs its own colon to distinguish it from a mode. -/
private def typedInputs (first : Bool) : List Field → List String → List String
  | [], rev => rev.reverse
  | .slot f :: fs, rev =>
    let more := match fs with
      | .slot next :: _ => f.type == next.type && f.mode == next.mode && (SlotMode.marker? f.place).isNone
      | _ => false
    let slot := if more then f.place else f.render
    let rev := if first then (f.mode.words slot).foldl (fun xs w => w :: xs) rev else slot :: rev
    typedInputs (!more) fs rev
  | f :: fs, rev => typedInputs true fs (f.entryToken :: rev)

/-- Alongside a logical declaration, the structured signature carries
    its access requirements. Standalone physical text spells them out. -/
def Signature.render (sig : Signature) (physical := sig.logical.isNone) : List String :=
  let typed := physical && sig.hasAccessModes
  let inputs := if typed then typedInputs true sig.entry [] else sig.entry.flatMap fun
    | .slot f => if f.byValue then ["val",f.render] else [f.render]
    | f => [f.entryToken]
  let exit := fun (e : Exit) => if e.inheritEntry then "=" :: e.fields else e.fields
  let ok := exit sig.ok
  -- A bare `err` ends the success clause of a physical header.
  let ok := if ok.contains "err" then
    let ty := (sig.formals.find? (·.name == "err")).bind (·.type) <|> sig.resultType "err"
    ok.replace "err" ("err:" ++ ty.getD "word")
  else ok
  let words := Signature.words inputs ok (exit sig.err) typed
  match sig.spawn? with
  | none => words
  | some allow => words ++ [if allow then "!{spawn}" else "!{}"]

end Vive.Source
