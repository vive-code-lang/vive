-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IR.Word
import Vive.Source.Module

namespace Vive.Compiler.WordCall

private structure Slot where
  name : String
  live : Bool

private def slot (frame : IR.Frame) (token : String) : Option Slot := do
  match token.splitOn ":" with
  | [name, "word"] =>
    if frame == .localSlots && name.endsWith "?" then return ⟨name.dropRight 1, false⟩
    return ⟨name, true⟩
  | [name] | [name, "vacant"] =>
    guard (frame == .partitioned)
    return ⟨name, false⟩
  | _ => none

private def list (words : List String) := if words == ["-"] then [] else words
private def spelled (words : List String) := if words.isEmpty then ["-"] else words

private def clause (words : List String) (marker : String) : Option (List String × List String) := do
  let (left, rest) := words.span (· != marker)
  return (left, ← rest.tail?)

private def exitSlots (frame : IR.Frame) (slots : List Slot) (words : List String) : Option (List String) := do
  let live := (slots.filter (·.live)).map (·.name)
  if words == ["="] then return live
  match frame with
  | .localSlots =>
    if words.head? == some "=" then return live ++ words.drop 1
    return list words
  | .partitioned => return ((← (list words).mapM (slot frame)).filter (·.live)).map (·.name)

def instruction (words : List String) := if words.head?.any (·.endsWith ":") then words.drop 1 else words

private def writesWord (op : String) :=
  op == "set" || op == "ctz" || (IR.Bin.common? (frame := .partitioned) op).isSome

private def scalarBody (d : Source.Declaration) := d.body.all fun ln =>
  let op := (instruction ln.words).head?
  op.isNone || op.any (fun name => writesWord name || (IR.Cmp.parse? name).isSome || name == "jump" || name == "return")

private def arguments (frame : IR.Frame) (body : Source.Declaration) : List String → Option (List Slot)
  | [] => some []
  | "val" :: token :: rest => do
    guard (frame == .localSlots)
    let s ← slot frame token
    guard s.live
    -- A mutable by-value formal needs a local copy. A read-only formal
    -- can be passed in the partition without restoring its caller's word.
    guard <| body.body.all fun ln =>
      match instruction ln.words with
      | op :: dst :: _ => !writesWord op || dst != s.name
      | _ => true
    return s :: (← arguments frame body rest)
  | token :: rest => do return (← slot frame token) :: (← arguments frame body rest)

/-- Word leaves have a calling-convention-independent body. Instantiate their
    entry and both exit frames at the call site. Every instance goes through the
    ordinary admission rules, including file visibility and operand aliasing. -/
def instantiate (fromFrame toFrame : IR.Frame) (d : Source.Declaration) : Option Source.Declaration := do
  guard (scalarBody d)
  let "proc" :: name :: "in" :: sig := d.words | none
  let (args, rest) ← clause sig "ok"
  let (yes, no) ← clause rest "err"
  let slots ← arguments fromFrame d (list args)
  let yes ← exitSlots fromFrame slots yes
  let no ← exitSlots fromFrame slots no
  let input := slots.map fun s =>
    if s.live then s.name ++ ":word"
    else if toFrame == .partitioned then s.name else s.name ++ "?:word"
  let exit := fun (names : List String) => spelled <|
    if toFrame == .partitioned then names.map (· ++ ":word") else names
  let header := (if d.isPrivate then ["private"] else []) ++ ["proc", name, "in"] ++ spelled input ++
    ["ok"] ++ exit yes ++ ["err"] ++ exit no
  return { d with header := { d.header with words := header } }

end Vive.Compiler.WordCall
