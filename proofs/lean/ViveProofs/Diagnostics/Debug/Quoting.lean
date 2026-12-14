-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Debug
import ViveProofs.Text.Scan

/-! VC-018. Native directives escape the file path as a C string.
    Relate the UTF-8 writer to the escape sequence for each scalar
    and read the complete literal to recover the original path. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.C (quoted)
open Vive.Core.Native ViveProofs.Text

def escape (c : Char) : List Char :=
  if c = '\\' then ['\\','\\']
  else if c = '"' then ['\\','"']
  else if c = '?' then ['\\','?']
  else if c = '\r' then ['\\','r']
  else if c = '\n' then ['\\','n']
  else [c]

private theorem shape (c : Char) :
    escape c = (quoted.escape? c).elim [c] String.data := by
  unfold quoted.escape?
  split <;> simp_all [escape] <;> rfl

private theorem escaped (s : String) (c : Char) :
    (quoted.append s c).data = s.data ++ escape c := by
  cases hit : quoted.escape? c <;> simp [quoted.append,shape,hit,String.push]

private theorem folded (xs : List Char) (s : String) :
    (xs.foldl quoted.append s).data = s.data ++ xs.flatMap escape := by
  induction xs generalizing s with
  | nil => simp
  | cons c cs ih => simp [ih,escaped,List.append_assoc]

private def plain (c : Char) := (quoted.escape? c).isNone

private theorem parts (xs : List Char) :
    xs.flatMap escape = xs.takeWhile plain ++ (xs.dropWhile plain).flatMap escape := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    cases code : quoted.escape? c <;> simp [plain,shape,code,ih]

theorem quote (path : String) :
    (quoted path).data = '"' :: path.data.flatMap escape ++ ['"'] := by
  let first : String.Pos := ⟨Vive.Text.scan path plain⟩
  have stopped : first = ⟨width (path.toList.takeWhile plain)⟩ := by
    simp [first,(Suffix.start path).scan]
  have partition : Suffix path 0 (path.toList.takeWhile plain ++ path.toList.dropWhile plain) := by
    simpa using Suffix.start path
  have before : path.extract 0 first = String.mk (path.toList.takeWhile plain) := by
    rw [stopped]; simpa using partition.extract
  have rest : Suffix path first.byteIdx (path.toList.dropWhile plain) := by
    simpa [stopped] using partition.advance
  let start := if first == 0 then "\"" else "\"" ++ path.extract 0 first
  have copied : start = "\"" ++ path.extract 0 first := by
    by_cases h : first = 0 <;> simp [start,h,String.extract]
  let body := String.foldlAux quoted.append path path.endPos first start
  have ready : (if first == path.endPos then "\"" ++ path else body) = body := by
    split
    · rename_i eq
      have all : Suffix path 0 (path.toList ++ []) := by simpa using Suffix.start path
      have entire : path.extract 0 path.endPos = path := by simpa [String.endPos,width] using all.extract
      unfold body
      rw [copied,beq_iff_eq.mp eq,entire,String.foldlAux,dif_neg (show ¬path.endPos < path.endPos from Nat.lt_irrefl _)]
    · rfl
  change ((if first == path.endPos then "\"" ++ path else body).push '"').data = _
  rw [ready]
  unfold body
  rw [copied,rest.foldl,before,parts path.data]
  simp only [String.push,folded,String.data_append]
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
theorem readPath_quote (path : String) : readPath (quoted path).data = some path := by
  rw [quote]
  simp [readPath,pathTail]

end ViveProofs.Diagnostics.Debug
