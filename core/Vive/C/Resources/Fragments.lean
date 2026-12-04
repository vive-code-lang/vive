-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Headers

/-! Locate declarations in mixed sections with object layout checks.
The object reader recognizes a complete guard and both assertion
branches before its typedef enters the token stream. -/
namespace Vive.C.Resources

private def header := "#include \"host_owned_storage.h\""

private def joinLines := String.intercalate "\n"

private def unguard (block : Objects.Declarations.Group) :=
  [joinLines (block.lines.take 2),joinLines block.typedef,joinLines (block.lines.drop (2+block.typedef.length))]

private def partition : Nat → List String → Option (List String)
  | _,[] => some []
  | fuel+1,rows => do
    let (plain,rest) := rows.span fun line => !line.trim.startsWith "#"
    let before := if plain.isEmpty then [] else [joinLines plain]
    let next :: tail := rest | return before
    if next = header then return before ++ [next] ++ (← partition fuel tail)
    let (block,tail) ← Objects.Declarations.group rest
    let _ ← Objects.Declarations.read block
    return before ++ unguard block ++ (← partition fuel tail)
  | 0,_ => none

private def split? (text : String) : Option (List String) := do
  guard (text.contains '#')
  let lines := text.splitOn "\n"
  partition lines.length lines

/-- Keep every original byte. The supported preprocessing groups put the
    guarded typedef and each adjacent stretch of ordinary code in its own
    fragment. Other sections stay intact. -/
def fragments (text : String) :=
  match split? text with
  | none => [text]
  | some blocks => if joinLines blocks = text then blocks else [text]

theorem original (text : String) : String.intercalate "\n" (fragments text) = text := by
  cases p : split? text with
  | none => simp [fragments,p,String.intercalate,String.intercalate.go]
  | some blocks =>
    simp only [fragments,p,joinLines]
    split
    · assumption
    · rfl

end Vive.C.Resources
