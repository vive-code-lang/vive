-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Line

namespace Vive.Surface.Frame.LocatedMessage

/-- Diagnostics identify a source row and, for a token, its column. -/
inductive Address where
  | token (column : Nat)
  | row

structure Diagnostic where
  file : String
  line : Nat
  address : Address
  reason : String

def render (file : Option String) (line : Nat) (at_ : Address) (text : String) :=
  let path := file.getD "<source>"
  match at_ with
  | .token col => s!"{path}:{line}:{col}: {text}"
  | .row => s!"{Vive.Source.lineLocation file line}: {text}"

/-- Consume a decimal field up to its separator. In particular, a
    colon in the path or in the reason stays in its original field. -/
def digits : Nat → List Char → Option (Nat × List Char)
  | n, ':' :: rest => some (n,rest)
  | n, ch :: rest =>
    if ch.isDigit then digits (10*n + (ch.toNat - '0'.toNat)) rest else none
  | _, [] => none

def number (input : List Char) : Option (Nat × List Char) := do
  guard (input.head?.any Char.isDigit)
  digits 0 input

def coordinates (input : List Char) : Option (Nat × Address × String) := do
  let (n,rest) ← number input
  if let ' ' :: text := rest then return (n,.row,text.asString)
  let (col,' ' :: text) ← number rest | none
  return (n,.token col,text.asString)

def unnamed (input : List Char) : Option (Nat × Address × String) := do
  let 'l' :: 'i' :: 'n' :: 'e' :: ' ' :: rest := input | none
  let (n,' ' :: text) ← number rest | none
  return (n,.row,text.asString)

def read (file : Option String) (message : String) : Option (Nat × Address × String) :=
  let path := (file.getD "<source>").toList
  let input := message.toList
  if input.take path.length == path then
    match input.drop path.length with
    | ':' :: rest => coordinates rest
    | _ => none
  else if file.isNone then unnamed input
  else none

def forFile (error file : String) : Option Diagnostic := do
  guard (error.startsWith file)
  let (line,address,reason) ← read (some file) error
  return ⟨file,line,address,reason⟩

def prefer (error : String) (best : Option Diagnostic) (file : String) : Option Diagnostic :=
  if best.any (fun p => p.file.length >= file.length) then best
  else forFile error file <|> best

/-- Prefer the longest known document whose name is followed by a valid
    address. A colon, space or decimal field can be part of the name. -/
def inFiles (files : List String) (error : String) : Option Diagnostic :=
  files.foldl (prefer error) none

end Vive.Surface.Frame.LocatedMessage
