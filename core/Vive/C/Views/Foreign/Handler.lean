-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.C.Scalar.Foreign.Handler
import Vive.C.Views.Worker.Variables

/-!
# Borrowed provider adapters

A descriptor occupies two consecutive arguments of the external
prototype. Read the data field and length from the same formal
parameter, and check its const qualification against the prototype.
The remaining word stages and both copy arms use the ordinary
provider parser, indexed by logical parameter position.
-/
namespace Vive.C.Views.Foreign
open Scalar (Tokens Actual)

structure Handler where
  params : Vars
  body : Scalar.Foreign.Handler

abbrev Handler.name (h : Handler) := h.body.name

def Handler.types (h : Handler) :=
  let slots := h.params.toArray
  h.body.operands.map fun arg => arg.bind fun idx => slots[idx]?.map (·.mode.kind)

namespace Parser

private def kinds (params : Vars) : {read // read = (word? params,fun p => view? params p)} := by
  let positions := params.positions
  let slots := Analysis.Indexed.ordinals params
  unfold word? number? typed? word32 view? index? namedAt
  simp only [positions.property,slots.property]
  exact ⟨_,rfl⟩

/-- A borrowed descriptor consumes two fields for one logical position. -/
private def arguments (word view : Scalar.Place → Option Nat) : List Actual → List Actual → Option (List Actual)
  | [], reversed => some reversed.reverse
  | ⟨.field p "data",false⟩ :: ⟨.field q "len",false⟩ :: rest, reversed =>
    if p == q && (view p).isSome then arguments word view rest (⟨p,false⟩ :: reversed) else none
  | a :: rest, reversed =>
    if a.pointer || (word a.place).isSome then arguments word view rest (a :: reversed) else none

private def operands (params : Vars) (args : List Actual) : Option (List Scalar.Variable × List Actual) := do
  let (word,view) := (kinds params).val
  let slots ← arguments word view args []
  -- The copy parser only needs the name and address form of each
  -- destination. Keep the complete declared types in Handler.params.
  return (params.map (fun v => ⟨.u64,v.name,v.mode.pointer⟩),slots)

def read (text : String) : Option Handler := do
  let ts ← Scalar.Foreign.Parser.tokens text
  let (formals,body) ← Scalar.Foreign.Parser.readWith Views.Parser.declarations.signature operands ts
  return ⟨formals,body⟩

def mode : Tokens → Option (Option Kind × Tokens)
  | .name "const" :: .name "uint8_t" :: .symbol "*" :: .symbol "," :: .name "size_t" :: ts =>
    some (some (.bytes false),ts)
  | .name "uint8_t" :: .symbol "*" :: .symbol "," :: .name "size_t" :: ts =>
    some (some (.bytes true),ts)
  | ts => do
    let (pointer,ts) ← Scalar.Foreign.Parser.mode ts
    return (if pointer then none else some .word,ts)

end Parser

/-- Keep the first complete prototype for each symbol in the supplied C unit. -/
def declarations (texts : List String) := Analysis.Associations.ofList (texts.flatMap fun text =>
  (Scalar.Parser.prototypes Read.named (Scalar.TokenReader.formals Parser.mode) text).toList)

def resolve (texts : List String) (sym : String) := texts.findSome? fun txt => (Parser.read txt).filter (·.name == sym)

end Vive.C.Views.Foreign
