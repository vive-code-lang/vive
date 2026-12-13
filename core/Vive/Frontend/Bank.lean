-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Names
import Vive.Core.IR.Bank

namespace Vive.Frontend

def wordArg (names : List String) (token : String) : Result Vive.Core.IR.Arg := do
  if let some n := token.toNat? then
    unless n < 2^64 do throw s!"literal '{token}' exceeds a word"
    return .lit n.toUInt64
  return .reg (← nameIndex "slot" token names)

namespace ViewSyntax

def natLiteral (token : String) : Result Nat :=
  token.toNat?.elim (.error s!"expected a natural literal, found '{token}'") .ok

def symbol (expected : String) : List String → Result (List String)
  | t :: rest => if t == expected then .ok rest else .error s!"expected '{expected}', found '{t}'"
  | [] => .error s!"expected '{expected}'"

def loan : List String → Result (Memory.Loan × List String)
  | "(" :: mode :: lo :: size :: rest => do
    let access ← match mode with
      | "read" => pure Memory.Mode.read | "write" => pure Memory.Mode.write
      | _ => throw "a child view needs read or write access"
    return (⟨⟨0, ← natLiteral lo, ← natLiteral size⟩, access⟩, rest)
  | _ => .error "expected a child view '(read|write start length ...)'"

/-- A scoped view embeds the existing finite loan language. Parentheses mark the
    two children of a sequence or fork. Access indices are relative to their loan. -/
def readView : Nat → List String → Result (Memory.Program × List String)
  | 0, _ => .error "incomplete view body"
  | _ + 1, "skip" :: rest => .ok (.skip, rest)
  | _ + 1, "load" :: i :: rest => do return (.access ⟨← natLiteral i, .load⟩, rest)
  | _ + 1, "store" :: i :: v :: rest => do
    return (.access ⟨← natLiteral i, .store (← natLiteral v)⟩, rest)
  | n + 1, "seq" :: tokens => do
    let (left, afterLeft) ← readView n (← symbol "(" tokens)
    let (right, afterRight) ← readView n (← symbol "(" (← symbol ")" afterLeft))
    return (.seq left right, ← symbol ")" afterRight)
  | n + 1, "fork" :: tokens => do
    let (a, inLeft) ← loan tokens
    let (left, afterLeft) ← readView n inLeft
    let (b, inRight) ← loan (← symbol ")" afterLeft)
    let (right, afterRight) ← readView n inRight
    return (.fork a left b right, ← symbol ")" afterRight)
  | _, _ => .error "expected skip, load, store, seq, or fork in a view"

end ViewSyntax

def bankNames := ["save","restore","copy","views","cleanup"]

def bankOperation (locals : List String) (words : List String) : Result Vive.Core.IR.Bank := do
  let slot := fun s => nameIndex "slot" s locals
  let value := wordArg locals
  match words with
  | ["copy", dst, d, src, s, n] =>
    return .copy (← slot dst) (← value d) (← slot src) (← value s) (← value n)
  | ["cleanup"] => return .cleanup
  | ["save", backing, v] => return .save (← slot backing) (← value v)
  | ["restore", dst, backing] => return .restore (← slot dst) (← slot backing)
  | "views" :: owner :: tokens =>
    let (body, rest) ← ViewSyntax.readView tokens.length tokens
    unless rest.isEmpty do throw s!"unexpected text after view: {String.intercalate " " rest}"
    return .views (← slot owner) body
  | _ => throw s!"unknown instruction or wrong operands: '{String.intercalate " " words}'"

end Vive.Frontend
