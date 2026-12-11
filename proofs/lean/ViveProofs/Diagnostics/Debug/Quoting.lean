-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Debug
import ViveProofs.Text.Cursor

/-! VC-018. Native directives escape the file path as a C string.
    Relate the UTF-8 writer to the escape sequence for each scalar
    and read the complete literal to recover the original path. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core.Native ViveProofs.Text

def escape (c : Char) : List Char :=
  if c = '\\' then ['\\','\\']
  else if c = '"' then ['\\','"']
  else if c = '?' then ['\\','?']
  else if c = '\r' then ['\\','r']
  else if c = '\n' then ['\\','n']
  else [c]

private theorem escaped (s : String) (c : Char) :
    (quotePath.append s c).data = s.data ++ escape c := by
  unfold quotePath.append
  split <;> simp_all [escape,String.push,String.data_append]

private theorem folded (xs : List Char) (s : String) :
    (xs.foldl quotePath.append s).data = s.data ++ xs.flatMap escape := by
  induction xs generalizing s with
  | nil => simp
  | cons c cs ih => simp [ih,escaped,List.append_assoc]

theorem quote (path : String) :
    (quotePath path).data = '"' :: path.data.flatMap escape ++ ['"'] := by
  have fold : path.foldl quotePath.append "\"" = path.data.foldl quotePath.append "\"" :=
    Suffix.foldl (i := 0) (Suffix.start path) _ _
  simp only [quotePath,fold,String.push,folded]
  rfl

def unescape : Char → Option Char
  | 'n' => some '\n'
  | 'r' => some '\r'
  | '\\' => some '\\'
  | '"' => some '"'
  | '?' => some '?'
  | _ => none

/-- A complete quoted path ends at a closing quote. A raw newline
    or a dangling escape invalidates the directive. -/
def takePath : List Char → Option (List Char)
  | [] => none
  | '\"' :: xs => if xs.isEmpty then some [] else none
  | '\r' :: _ | '\n' :: _ => none
  | ['\\'] => none
  | '\\' :: c :: xs => do
    return (← unescape c) :: (← takePath xs)
  | c :: xs => (takePath xs).map (c::·)

def readPath : List Char → Option String
  | '"'::cs => (takePath cs).map String.mk
  | _ => none

private theorem pathTail (xs : List Char) : takePath (xs.flatMap escape ++ ['"']) = some xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.append_assoc, escape]
    repeat' first | split | (simp_all [takePath,unescape])

/-- Quotes, backslashes, question marks and physical line separators
    round-trip, with all other Unicode scalars copied verbatim. -/
theorem readPath_quote (path : String) : readPath (quotePath path).data = some path := by
  rw [quote]
  simp [readPath,pathTail]

end ViveProofs.Diagnostics.Debug
