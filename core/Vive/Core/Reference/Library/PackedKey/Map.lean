-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Text.Read
import Vive.Core.Reference.Library.PackedKey.TextView.Read
import Vive.Core.Reference.Library.PackedKey.Policy.Explicit
import Vive.Core.Reference.Library.ContentKey.Profile
import Vive.Core.Reference.Library.Adapter.Contract

namespace Vive.Core.Reference.Library.PackedKey.Map
open Adapter Adapter.Raw
variable [DecidableEq Instr]

private def profile :=
  "A backed byte query with length fitting a word. A valid map with reachable, distinct packed keys of " ++
  "ceil(byte count / 8) words each. Matching compares the zero-padded query words and byte counts"
private def work := "query words + skipped buckets + (1 + query words) × earlier equal digests"

private def borrowed (hit : String) : Meaning :=
  ⟨"Vive.Core.Reference.Library.PackedKey.Borrow.spec",
    profile,hit,"Refuses an absent key","Preserves the map, byte view and memory",work⟩

private def borrow (kind : Borrow.Kind) (hit : String) (v := Ty.word) : Contract :=
  Snapshot.method (borrowed hit) (if kind==.copy then Snapshot.domain v else none)
    (fun p => (Borrow.paths kind p).family) (·.read) .value (fun _ _ _ => ⟨_,rfl⟩)

private def erased (pair : Bool) : Meaning :=
  ⟨"Vive.Core.Reference.Library.PackedKey.Erase.spec",profile,
    (if pair then "Transfers the resident key and value" else "Transfers the resident value and releases its key"),
    "Refuses an absent key without changing the map or memory",
    ("Preserves the query, capacity and every other binding" ++ if pair then ", and memory" else ""),
    "max("++work++", table width)"⟩

private def erase (pair : Bool) (v : Ty) : Contract :=
  Snapshot.method (erased pair) (Snapshot.domain v) (fun p => (Erase.paths pair p).family)
    (·.read) .value (fun _ _ _ => ⟨_,rfl⟩)

private def put : Contract :=
  rule "Vive.Core.Reference.Library.PackedKey.Put.Request.spec"
    "A backed byte query with length fitting a word. A valid map with reachable, distinct packed keys"
    "Stores the proposal. A hit keeps the resident key and releases the temporary key and old value"
    "Retains the table and proposal if packing or growth refuses. A refused write releases the packed owner"
    "Preserves the byte view and all other bindings. Records exact allocation and release effects"
    "complete query packets + maximum write probe or rehash work" Put.Request.spec Put.certify?

private def getText : Contract :=
  rule "Vive.Core.Reference.Library.PackedKey.TextView.spec"
    "A valid map of packed keys with ceil(byte count / 8) words each. An owned string of representable byte length"
    "Lends the value matched by all string bytes"
    "Refuses an absent key"
    "Preserves the borrowed inputs and memory"
    "query words + skipped buckets + (1 + query words) × earlier equal digests" TextView.spec TextView.certify?

private def putText : Contract :=
  rule "Vive.Core.Reference.Library.PackedKey.Text.spec"
    "A valid map of distinct packed keys and a backed byte view whose length fits a word"
    "Updates the value at the key formed from the UTF-8 bytes. A hit keeps the resident key"
    "Malformed input refuses before packing. Packing or growth may refuse a valid key. All refusals retain the map and proposal"
    "Preserves the byte view and every other binding, with exact allocation and release effects"
    "byte length + complete query packets + maximum write probe or rehash work" Text.spec Text.certify?

private def byPolicy (graph : Option Checked) (take : Bool) (types : List Ty) : Option Contract := do
  let some p := graph | none
  let [.named policy ps,.named key ks,_] := types | none
  let some [] := ContentKey.fieldTypes? p policy ps | none
  let some [.owner,.word] := ContentKey.fieldTypes? p key ks | none
  let base := if take then erased true else borrowed "Lends the resident key and value"
  let text := {base with
    model:="Vive.Core.Reference.Library.PackedKey.Policy.spec",
    input:=base.input++". The borrowed policy is a record without fields"}
  return ⟨text,Probe.Input,Policy.spec take,Policy.certify? take⟩

def get (graph : Option Checked) : Registry
  | "map_get_key_value_by",ts => byPolicy graph false ts
  | "map_remove_entry_by",ts => byPolicy graph true ts
  | "put_text",[_] => some putText
  | "get_text",[_] => some getText
  | "map_put_bytes",[_] => some put
  | "map_get_key_value_bytes",[_] => some (borrow .pair "Lends the resident key and value")
  | "map_get_bytes",[_] => some (borrow .get "Lends the resident value")
  | "map_copy_bytes",[v] => do
    if !Snapshot.supports graph v then none
    return borrow .copy "Copies the resident value" v
  | "map_remove_entry_bytes",[v] => some (erase true v)
  | "map_remove_bytes",[v] => some (erase false v)
  | _,_ => none
end Vive.Core.Reference.Library.PackedKey.Map
