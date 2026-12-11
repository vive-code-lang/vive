-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Lexer

/-! Each complete flat struct declaration names its word fields in
ordinal order. Retain the source sections for declaration evidence. -/
namespace Vive.C.Mapped.Body

structure Products where
  declarations : List String := []
  entries : List (String × Nat) := []

def memberName (i : Nat) := "f" ++ toString i

private def members (ordinal : Nat) : Scalar.Tokens → Option ((String × Nat) × Scalar.Tokens)
  | .name "uint64_t" :: .name field :: .symbol ";" :: ts =>
    if field == memberName ordinal then members (ordinal+1) ts else none
  | .symbol "}" :: .name alias :: .symbol ";" :: ts =>
    if ordinal > 0 && Scalar.Lexer.identifier alias then some ((alias,ordinal),ts) else none
  | _ => none

private def sequence : Nat → Scalar.Tokens → Option (List (String × Nat))
  | _,[] => some []
  | n+1,.name "typedef" :: .name "struct" :: .symbol "{" :: ts => do
    let (entry,tail) ← members 0 ts
    return entry :: (← sequence n tail)
  | _,_ => none

def typedefsFromTokens (ts : Scalar.Tokens) := sequence ts.length ts

/-- A declaration section can contain consecutive typedefs. -/
def typedefs (text : String) : Option (List (String × Nat)) :=
  (Scalar.Lexer.tokenize text).bind typedefsFromTokens

def products (ds : List String) : Products := ⟨ds,ds.flatMap (fun t => (typedefs t).getD [])⟩

theorem declared (hit : (alias,k) ∈ (products texts).entries) :
    ∃ text ∈ texts, ∃ entries, typedefs text = some entries ∧ (alias,k) ∈ entries := by
  obtain ⟨text,used,member⟩ := List.mem_flatMap.mp hit
  cases got : typedefs text with
  | none => simp [got] at member
  | some xs => exact ⟨text,used,xs,got,by simpa [got] using member⟩

end Vive.C.Mapped.Body
