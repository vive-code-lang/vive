-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Debug
import ViveProofs.Text.Replace

/-! VC-018. Native directives escape the file path as a C string.
    Characterize the actual series of UTF-8 replacements, then read
    the resulting literal to recover the original path. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core.Native ViveProofs.Text

def escape (c : Char) : List Char :=
  if c = '\\' then ['\\','\\']
  else if c = '"' then ['\\','"']
  else if c = '?' then ['\\','?']
  else if c = '\r' then ['\\','r']
  else if c = '\n' then ['\\','n']
  else [c]

private def replaced (xs : List Char) :=
  substitute '\n' ['\\','n'] (substitute '\r' ['\\','r']
    (substitute '?' ['\\','?'] (substitute '"' ['\\','"'] (substitute '\\' ['\\','\\'] xs))))

private theorem passes (xs : List Char) : replaced xs = xs.flatMap escape := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,←ih]
    simp only [escape]
    repeat' first | split | (simp_all [replaced])

private theorem chars (x y : String) : (x ++ y).data = x.data ++ y.data := rfl

theorem quote (path : String) :
    (quotePath path).data = '"' :: path.data.flatMap escape ++ ['"'] := by
  unfold quotePath
  simp only [chars]
  simp only [show "\n" = String.singleton '\n' from rfl, show "\r" = String.singleton '\r' from rfl,
    show "?" = String.singleton '?' from rfl, show "\"" = String.singleton '"' from rfl,
    show "\\" = String.singleton '\\' from rfl,replace_scalar]
  change '"' :: replaced path.data ++ ['"'] = _
  rw [passes]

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
