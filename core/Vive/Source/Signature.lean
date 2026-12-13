-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Delimited
import Vive.Source.Signature.Modes
import Vive.Source.Clauses
import Vive.SourceSlots.Names

/-! Read the entry slots and both exit clauses of a physical frame. -/
namespace Vive.Source.Signature

private abbrev Result := Except String

def field (token : String) (mode : SlotMode) : Result Field := do
  if mode == .place && hasMarker token '@' then return .capability token
  if mode == .place && hasMarker token '%' then return .group token
  match splitFields token ':' with
  | [name] => return .slot ⟨← SourceSlots.identifier name, none, false, mode, none⟩
  | [raw, type] =>
    let (name, vacant) ← SourceSlots.storageSlotName raw
    if type.isEmpty then throw s!"expected a type in '{token}'"
    if type == "vacant" then return .slot ⟨name, none, false, mode, none⟩
    return .slot ⟨name, some type, !vacant, mode, none⟩
  | _ => throw s!"expected name:type, got '{token}'"

def fields : List String → Result (List Field)
  | [] => pure []
  | ["val"] | "val" :: "val" :: _ => throw "expected a word parameter after 'val'"
  | "val" :: token :: rest => return (← field token .value) :: (← fields rest)
  | token :: rest => return (← field token .place) :: (← fields rest)

/-- In a typed entry, commas can abut either group. A comma within
    angle brackets belongs to the type, as in `range<1,99>`. -/
def groupWords (word : String) : List String :=
  if word.contains ',' then scan 0 "" word.toList else [word]
where
  emit (w : String) (rest : List String) := if w.isEmpty then rest else w :: rest
  scan (depth : Nat) (w : String) : List Char → List String
    | [] => emit w []
    | c :: cs =>
      if c == ',' && depth == 0 then emit w ("," :: scan 0 "" cs)
      else scan (if c == '<' then depth+1 else if c == '>' then depth-1 else depth) (w.push c) cs

/-- In parentheses the last name supplies a group's type. A leading
    mode applies to the group and each `?` applies only to its own name.
    A pending mode means the group still needs an annotation. -/
def typedFields (pending : Option SlotMode) : List String → Result (List Formal)
  | [] =>
    if pending.isSome then throw "expected a type at the end of the slot group"
    else pure []
  | token :: rest => do
    if let some mode := SlotMode.marker? token then
      if pending.isSome then throw s!"expected a typed slot before '{token}'"
      return ← typedFields (some mode) rest
    let mode := pending.getD .place
    if token.contains ':' then
      let .slot f ← field token mode | throw "use 'in' for frame groups and grants"
      let more ← match rest with
        | "," :: tail => typedFields none tail
        | tail => typedFields none tail
      return f :: more
    let (name,vacant) ← SourceSlots.storageSlotName token
    let more ← typedFields (some mode) rest
    let next := more.head!
    return {next with name, live := next.type.isSome && !vacant} :: more

def grouped (words : List String) := typedFields none (words.flatMap groupWords)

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
    return ((← grouped args).map Field.slot,rest)
  | _ => throw "expected 'in <slots>' or '(<typed slots>)', then 'ok <slots> err <slots>'"

def parse (words : List String) : Result Signature := do
  let (args,rest) ← readEntry words
  let (yes,no) ← splitClause "err" rest
  let spawn? := match no.getLast? with
    | some "!{spawn}" => some true
    | some "!{}" => some false
    | _ => none
  return {entry := args, ok := ← exit yes, err := ← exit (if spawn?.isSome then no.dropLast else no), spawn?}

end Vive.Source.Signature
