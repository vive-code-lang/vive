-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Spelling

namespace Vive.Source

/-- A physical slot and its lender are raw operands. Its type uses
    the same source spelling as a logical declaration. -/
private def spellField (physical : Bool) (word : String) : String :=
  if !word.contains '-' then word else
    let name := if physical then id else Surface.spellType
    match annotation? word with
    | some (key,ty) =>
      let t := if physical then Surface.Frame.unanchored ty else ty
      name key ++ ":" ++ Surface.spellType t ++ ty.drop t.length
    | none => name word

def spellFields (words : List String) (physical : Bool) : List String :=
  if words.any (·.contains '-') then words.map (spellField physical) else words

/-- Restore the source permissions and constructor defaults carried beside a
    physical header. Only the typed end of a group needs its initializer. -/
def Declaration.nominalWords (d : Declaration) : List String := Id.run do
  let mut words := match d.header.words with
    | "private" :: "resource" :: rest => "resource" :: rest
    | "private" :: rest => "opaque" :: rest
    | "type" :: name :: "packed" :: fields => "packed" :: name :: fields
    | head => head
  if let some fields := d.fieldDefaults? then
    let values := Std.HashMap.ofList fields
    let mut rendered := #[]
    let mut arm := ""
    let mut nextTag := false
    for w in words do
      if nextTag then arm := memberName w ++ "."
      nextTag := w == "=" || w == "|"
      let key := w.takeWhile (· != ':')
      let value := if key == w then none else values[arm ++ key]?
      let w := spellField false w
      rendered := rendered.push (value.elim w fun n => w ++ "=" ++ toString n)
    words := rendered.toList
  else words := spellFields words (d.words.head? == some "frame")
  if let some (_,values) := d.emptyValue? then
    let fields := values.map fun (key,n) => Surface.spellType key ++ ":" ++ toString n
    let zero := if fields.isEmpty then "zero" else "zero(" ++ ",".intercalate fields ++ ")"
    words := words ++ if words.contains "derive" then [zero] else ["derive",zero]
  return if d.exported then "pub" :: words else words

end Vive.Source
