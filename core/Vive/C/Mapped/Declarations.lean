-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser.Declarations

/-! Read complete guarded C record definitions. Field order, names
and types are part of the public application layout. -/
namespace Vive.C.Mapped.Declarations
open Scalar (Tokens)
open Body (CType)

structure Record where
  name : String
  fields : List (String × CType)
  deriving Repr, DecidableEq

private def fields : Nat → Tokens → Option (List (String × CType))
  | _,[.symbol "}",.symbol ";"] => some []
  | n+1,ts => do
    let (v,.symbol ";" :: rest) ← Body.Parser.declaration false ts | none
    return (v.name,v.ty) :: (← fields n rest)
  | _,_ => none

def parse : List String → Option Record
  | begin_ :: macro_ :: rest => do
    guard (begin_.startsWith "#ifndef VIVE_DECL_")
    let (lines,_ :: _) := rest.span (· != "#endif") | none
    let .name "struct" :: .name tag :: .symbol "{" :: body ← Scalar.Lexer.tokenize (String.intercalate "\n" lines) | none
    guard (begin_ == "#ifndef VIVE_DECL_" ++ tag && macro_ == "#define VIVE_DECL_" ++ tag && Scalar.Lexer.identifier tag)
    let members ← match body with
      | [.name "unsigned",.name "char",.name "reserved",.symbol ";",.symbol "}",.symbol ";"] => some []
      | ts => fields ts.length ts
    guard (decide (members.map Prod.fst).Nodup)
    return ⟨"struct " ++ tag,members⟩
  | _ => none

def definitions : List String → List Record
  | [] => []
  | line :: later => (parse (line::later)).toList ++ definitions later

def read (texts : List String) := texts.flatMap fun t => definitions (t.splitOn "\n")

private theorem visible {lines : List String} (hit : rec_ ∈ definitions lines) :
    ∃ n, parse (lines.drop n) = some rec_ := by
  induction lines with
  | nil => simp [definitions] at hit
  | cons s ss ih =>
    rcases List.mem_append.mp hit with first|later
    · exact ⟨0,Option.mem_toList.mp first⟩
    · obtain ⟨i,eq⟩ := ih later
      exact ⟨i+1,eq⟩

theorem found (hit : rec_ ∈ read texts) :
    ∃ section_ ∈ texts, ∃ line, parse ((section_.splitOn "\n").drop line) = some rec_ := by
  obtain ⟨source,member,hit⟩ := List.mem_flatMap.mp hit
  exact ⟨source,member,visible hit⟩

end Vive.C.Mapped.Declarations
