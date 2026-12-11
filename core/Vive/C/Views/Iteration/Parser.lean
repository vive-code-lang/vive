-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Iteration.Cells
import Vive.C.Views.Iteration.Lap
import Vive.C.Views.Preheader.Parser

/-! Read the private declarations, unsigned for test, labels,
    per-lap updates, and final destination as a single lexical
    region. The body reader retains the original statements. -/
namespace Vive.C.Views.Iteration
open Scalar (Expr Tokens TokenReader)

structure Body (α : Type) where
  init : Opening
  rows : List (String × α)
  next : String
  exit : String

private def locals? (decls : List (String × Expr)) (changes : List (String × UInt64)) : Option (List Memo) := do
  let locals := decls.map Prod.fst
  let updates := changes.map Prod.fst
  guard (locals.Nodup ∧ updates.Nodup ∧ updates ⊆ locals)
  return decls.map fun (name,e) => ⟨name,e,(changes.lookup name).getD 0⟩

def parse (read : TokenReader α) (ts : Tokens) : Option (Body α × Tokens) := do
  let (gate,.symbol "{" :: ts) ← Preheader.Guard.parse ts | none
  let (decls,ts) := TokenReader.many declaration ts
  let (lap,ts) ← Lap.parse read ts
  let labels := lap.rows.map Prod.fst
  guard (lap.head ∈ labels ∧ lap.exit ∉ labels ∧ lap.fallback ∉ labels ∧ (lap.next::labels).Nodup)
  let memos ← locals? decls lap.changes
  return (⟨⟨⟨gate,lap.head,lap.fallback⟩,memos⟩,lap.rows,lap.next,lap.exit⟩,ts)

end Vive.C.Views.Iteration
