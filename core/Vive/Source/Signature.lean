-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Types
import Vive.Source.Clauses
import Vive.SourceSlots

/-! Read the entry slots and both exit clauses of a physical frame. -/
namespace Vive.Source.Signature

private abbrev Result := Except String

def field (token : String) (byValue : Bool) : Result Field := do
  if !byValue && token.startsWith "@" then return .capability token
  if !byValue && token.startsWith "%" then return .group token
  match token.splitOn ":" with
  | [name] => return .slot ⟨← SourceSlots.identifier name, none, false, byValue, none⟩
  | [raw, type] =>
    let (name, vacant) ← SourceSlots.storageSlotName raw
    if type.isEmpty then throw s!"expected a type in '{token}'"
    if type == "vacant" then return .slot ⟨name, none, false, byValue, none⟩
    return .slot ⟨name, some type, !vacant, byValue, none⟩
  | _ => throw s!"expected name:type, got '{token}'"

def fields : List String → Result (List Field)
  | [] => pure []
  | ["val"] | "val" :: "val" :: _ => throw "expected a word parameter after 'val'"
  | "val" :: token :: rest => return (← field token true) :: (← fields rest)
  | token :: rest => return (← field token false) :: (← fields rest)

/-- In parentheses the last name supplies a group's type. A leading
    `val` applies to the group and each `?` applies only to its own name.
    A pending mode means the group still needs an annotation. -/
def typedFields (pending : Option Bool) : List String → Result (List Formal)
  | [] =>
    if pending.isSome then throw "expected a type at the end of the slot group"
    else pure []
  | token :: rest => do
    if token == "val" then
      if pending.isSome then throw "expected a typed slot before 'val'"
      return ← typedFields (some true) rest
    let byValue := pending.getD false
    if token.contains ':' then
      let word := if token.endsWith "," then token.dropRight 1 else token
      let .slot f ← field word byValue | throw "use 'in' for frame groups and grants"
      return f :: (← typedFields none rest)
    let (name,vacant) ← SourceSlots.storageSlotName token
    let more ← typedFields (some byValue) rest
    let next := more.head!
    return {next with name, live := next.type.isSome && !vacant} :: more

def exit : List String → Result Exit
  | "=" :: more => pure ⟨true, more⟩
  | words => return ⟨false, ← items words⟩

def readEntry : List String → Result (List Field × List String)
  | "in" :: rest => do
    let (args,rest) ← splitClause "ok" rest
    return (← fields (← items args),rest)
  | "(" :: rest => do
    let (args,tail) ← splitClause ")" rest
    let "ok" :: rest := tail | throw "expected 'ok' after ')'"
    return ((← typedFields none args).map Field.slot,rest)
  | _ => throw "expected 'in <slots>' or '(<typed slots>)', then 'ok <slots> err <slots>'"

def parse (words : List String) : Result Signature := do
  let (args,rest) ← readEntry words
  let (yes,no) ← splitClause "err" rest
  return {entry := args, ok := ← exit yes, err := ← exit no}

end Vive.Source.Signature
