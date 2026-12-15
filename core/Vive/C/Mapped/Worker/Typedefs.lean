-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Syntax
import Vive.C.Resources.Registry

/-! Read complete product and variant typedefs, including when a
declaration section also contains their drop helpers. -/
namespace Vive.C.Mapped.Body

private def shape : String × Resources.Layout → Option (String × RecordShape String)
  | (name,.product fields) => some (name,.fields fields)
  | (name,.tagged "uint8_t" arms) => some (name,.arms (arms.map List.length) arms.flatten)
  | _ => none

def typedefs (text : String) : Option (List (String × RecordShape String)) := do
  if text.startsWith "#ifndef VV_DEFINED_" then
    return (Resources.definitions (Resources.locate [text])).filterMap (fun (name,_,l) => shape (name,l))
  let ts ← Scalar.Lexer.tokenize text
  return (Resources.chunks ts).filterMap fun part => (Resources.typedef part).bind shape

def products (ds : List String) : Products := ⟨ds,ds.flatMap (fun t => (typedefs t).getD [])⟩

theorem declared (hit : (alias,k) ∈ (products texts).entries) :
    ∃ text ∈ texts, ∃ entries, typedefs text = some entries ∧ (alias,k) ∈ entries := by
  obtain ⟨text,used,member⟩ := List.mem_flatMap.mp hit
  cases got : typedefs text with
  | none => simp [got] at member
  | some xs => exact ⟨text,used,xs,got,by simpa [got] using member⟩

end Vive.C.Mapped.Body
