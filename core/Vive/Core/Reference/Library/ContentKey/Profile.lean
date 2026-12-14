-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Contract
import Vive.Core.Reference.Library.ProductKey.Read
import Vive.Core.Requirements.Predicate

namespace Vive.Core.Reference.Library.ContentKey
open Adapter.Raw ProductKey

inductive Shape where
  | word | owner | structured (input : String)
  deriving BEq

def Shape.structural (s : Shape) := s != .word

private def packed :=
  "Distinct record keys with an owner followed by a word. Equality compares both the owner's contents and the word. "++
  "Each owner length fits in a word. Key length counts owner words"
private def records :=
  "Distinct record keys made of words, integers, owners and nested records. "++
  "Equality compares each integer value and all owner contents. "++
  "Each owner length fits in a word. Key length counts all owner words"
private def narrow :=
  "Distinct integer keys compared at their declared width and signedness. Key length is zero"

/-- A cached rehash can run without inspecting its keys. Use the
    source key bound to distinguish products from tagged alternatives. -/
private def fieldTypes? (p : Checked) (key : String) (args : List Ty) : Option (List Ty) := do
  let _ ← Requirements.Property.parameters p.records .key (.named key args)
  let r ← p.findRecord? key
  return (r.fieldsAt args).map (·.ty)

/-- Select the field model from the checked graph. Before worker selection
    the authored catalog can only propose the standard packed layout. -/
def structural (p : Option Checked) (ty : Ty)
    (build : Domain → Shape → Option Contract) : Option Contract :=
  match ty with
  | .octet => build (integer .octet) (.structured narrow)
  | .integer d => build (integer d.storage) (.structured narrow)
  | .named key args =>
    match p with
    | some graph => do
      let some types := fieldTypes? graph key args | none
      let row ← fields? graph types
      build row.domain (.structured (if types==[.owner,.word] then packed else records))
    | none => do
      let d := (Fields.cons owner (Fields.cons scalar Fields.empty)).domain
      let c ← build d (.structured packed)
      return {c with read? := fun graph q => do
        guard ((← fieldTypes? graph key args) == [.owner,.word])
        c.read? graph q}
  | _ => none

end Vive.Core.Reference.Library.ContentKey
