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

def exit : List String → Result Exit
  | "=" :: more => pure ⟨true, more⟩
  | words => return ⟨false, ← items words⟩

def parse (words : List String) : Result Signature := do
  let "in" :: rest := words | throw "expected 'in <slots> ok <slots> err <slots>'"
  let (args, rest) ← splitClause "ok" rest
  let (yes, no) ← splitClause "err" rest
  return {entry := ← fields (← items args), ok := ← exit yes, err := ← exit no}

end Vive.Source.Signature
