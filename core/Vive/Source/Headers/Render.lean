-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax

namespace Vive.Source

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
    words := words.map fun w =>
      let key := w.takeWhile (· != ':')
      if key == w then w else (values[key]?).elim w fun n => w ++ "=" ++ toString n
  if let some (_,values) := d.emptyValue? then
    let fields := values.map fun (key,n) => key ++ ":" ++ toString n
    let zero := if fields.isEmpty then "zero" else "zero(" ++ ",".intercalate fields ++ ")"
    words := words ++ if words.contains "derive" then [zero] else ["derive",zero]
  return if d.exported then "pub" :: words else words

end Vive.Source
