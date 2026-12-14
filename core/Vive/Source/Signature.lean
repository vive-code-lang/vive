-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan
import Vive.Source.Delimited
import Vive.Source.Signature.Modes
import Vive.Source.FrameMarkers
import Vive.Source.Clauses
import Vive.SourceSlots.Names

/-! Read the entry slots and both exit clauses of a physical frame. -/
namespace Vive.Source.Signature

private abbrev Result := Except String

def typed (name type : String) (vacant : Bool) (mode : SlotMode) : Field :=
  if type = "vacant" then .slot ⟨name,none,false,mode,none⟩
  else .slot ⟨name,some type,!vacant,mode,none⟩

/-- Only the first colon separates a slot name from its type. A symbolic
    width can use a qualified member such as `Axis::Last`. -/
def spelling? (token : String) : Option (String × String) :=
  let pos := Vive.Text.scan token (· != ':')
  if pos == token.utf8ByteSize then none else
    some (token.extract 0 ⟨pos⟩,token.extract ⟨pos+1⟩ token.endPos)

def field (token : String) (mode : SlotMode) : Result Field := do
  if mode == .place && hasMarker token '@' then return .capability token
  if mode == .place && hasMarker token '%' then return .group token
  match spelling? token with
  | none => return .slot ⟨← SourceSlots.identifier token, none, false, mode, none⟩
  | some (raw,type) =>
    let (name, vacant) ← SourceSlots.storageSlotName raw
    if type.isEmpty then throw s!"expected a type in '{token}'"
    return typed name type vacant mode

/-- In a typed entry, commas can abut either group. A comma within
    angle brackets belongs to the type, as in `range<1,99>`. -/
def groupWords (word : String) : List String :=
  if word.contains ',' then scan 0 "" word.toList [] else [word]
where
  emit (w : String) (rev : List String) := if w.isEmpty then rev else w :: rev
  scan (depth : Nat) (w : String) : List Char → List String → List String
    | [], rev => (emit w rev).reverse
    | c :: cs, rev =>
      if c == ',' && depth == 0 then scan 0 "" cs ("," :: emit w rev)
      else scan (if c == '<' then depth+1 else if c == '>' then depth-1 else depth) (w.push c) cs rev

/-- In parentheses the last name supplies a group's type. A leading
    mode applies to the group and each `?` applies only to its own name.
    A frame state or grant occupies its own entry position. -/
inductive SlotPrefix where
  | empty
  | declared (field : Field) (prev : SlotPrefix)
  | shared (token name : String) (vacant : Bool) (prev : SlotPrefix)

def SlotPrefix.complete : SlotPrefix → List Field → Result (List Field)
  | .empty, rest => .ok rest
  | .declared f prev, rest => prev.complete (f :: rest)
  | .shared token name vacant prev, rest =>
    if let .slot next :: _ := rest then
      prev.complete (.slot {next with name, live := next.type.isSome && !vacant} :: rest)
    else .error s!"expected a type for '{token}' before the frame or grant"

private def missingValue := "expected a word parameter after 'val'"

/-- Read names and access modes from the left. Apply the validated
    steps from the right so the last name supplies each group's type. -/
def readFields (typed : Bool) (pending : Option SlotMode) : List String → SlotPrefix → Result (List Field)
  | [], steps => if pending.isSome then .error (if typed then "expected a type at the end of the slot group" else missingValue)
    else steps.complete []
  | token :: rest, steps =>
    let mark := if typed then SlotMode.marker? token else if token == "val" then some .value else none
    if let some mode := mark then
      if pending.isSome then .error (if typed then s!"expected a typed slot before '{token}'" else missingValue)
      else readFields typed (some mode) rest steps
    else
      let mode := pending.getD .place
      if !typed || (token.contains ':' || hasMarker token '@' || hasMarker token '%') then
        match field token mode with
        | .error why => .error why
        | .ok f =>
          let skip := (typed && rest.head? == some ",").toNat
          readFields typed none (rest.drop skip) (.declared f steps)
      else
        match SourceSlots.storageSlotName token with
        | .error why => .error why
        | .ok (n,v) => readFields typed (some mode) rest (.shared token n v steps)
termination_by ws _ => ws.length

def fields (words : List String) := readFields false none words .empty

def typedFields (pending : Option SlotMode) (words : List String) := readFields true pending words .empty

def grouped (words : List String) := typedFields none (words.flatMap groupWords)

def mask : List String → Exit
  | "=" :: rest => ⟨true,rest⟩
  | names => ⟨false,names⟩

def exit (words : List String) : Result Exit := do
  return mask (← items words)

def readEntry : List String → Result (List Field × List String)
  | "in" :: rest => do
    let (args,rest) ← splitClause "ok" rest
    return (← fields (← items args),rest)
  | "(" :: rest => do
    let (args,tail) ← splitClause ")" rest
    let "ok" :: rest := tail | throw "expected 'ok' after ')'"
    return (← grouped args,rest)
  | _ => throw "expected 'in <slots>' or '(<typed slots>)', then 'ok <slots> err <slots>'"

def spelled (f : Signature) : Result Signature :=
  match f.badFrame? with
  | some w => .error s!"invalid frame reference '{w}'"
  | none => .ok f

def parse (words : List String) : Result Signature := do
  let (args,rest) ← readEntry words
  let (yes,no) ← splitClause "err" rest
  let (spawn?,no) := splitSpawn no
  spelled {entry := args, ok := ← exit yes, err := ← exit no, spawn?}

end Vive.Source.Signature
