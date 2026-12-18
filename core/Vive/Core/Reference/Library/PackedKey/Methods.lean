-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Set.Read
import Vive.Core.Reference.Library.PackedKey.Map
import Vive.Core.Reference.Library.PackedKey.From.Read
import Vive.Core.Reference.Library.PackedKey.Element.Read
import Vive.Core.Reference.Library.PackedKey.Length
import Vive.Core.Reference.Library.PackedKey.Starts.Read
import Vive.Core.Reference.Library.PackedKey.Ascii.Read
import Vive.Core.Reference.Library.PackedKey.Export.All
import Vive.Core.Reference.Library.PackedKey.Copy.Read
import Vive.Core.Reference.Library.PackedKey.Grow.Read
import Vive.Core.Reference.Library.PackedKey.SetByte.Read
import Vive.Core.Reference.Library.PackedKey.Prefix.Read
import Vive.Core.Reference.Library.PackedKey.BytesHash.Read
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Read
import Vive.Core.Reference.Library.Adapter.Forward
import Vive.Core.Reference.Library.Adapter.Contract

namespace Vive.Core.Reference.Library.PackedKey.Methods
open Adapter Adapter.Raw
variable [DecidableEq Instr]

private def input := "Any backed byte view whose length fits a word"
private def frame := "Preserves the borrowed inputs and memory"
private def unit := "number of complete eight-byte packets"

def hash := rule "Vive.Core.Reference.Library.PackedKey.BytesHash.spec"
  input "Returns the structural hash of the packed words and byte count" "Always succeeds" frame unit
  BytesHash.spec (Forward.total? 2 (fun _ => ⟨rfl,rfl⟩) (fun _ => rfl) BytesHash.certify?)

def equal := rule "Vive.Core.Reference.Library.PackedKey.BytesMatch.spec"
  (input++". The stored owner has exactly ceil(byte count / 8) words")
  "Returns true exactly when the stored words and byte count equal those of the packed query"
  "Always succeeds" frame unit
  BytesMatch.spec (Forward.predicate? 2 BytesMatch.Input.same (fun _ => rfl) BytesMatch.certify?)

private def allocation := "Preserves all inputs and records the exact allocation effects"
private def constant := "constant"

def length := rule "Vive.Core.Reference.Library.PackedKey.Length.spec"
  "A record with an owner and a byte count" "Returns the stored byte count" "Always succeeds"
  "Preserves the borrowed key and memory" constant Length.spec
  (Forward.total? 2 (fun _ => ⟨rfl,rfl⟩) (fun _ => rfl) Length.certify?)

def element := rule "Vive.Core.Reference.Library.PackedKey.Element.spec"
  "A resident with exactly ceil(byte count / 8) words and any word index"
  "Returns the octet at the given index as a word" "Refuses an index at or past the byte count"
  "Preserves the key, index and memory" constant Element.spec
  (Forward.read? 3 (fun _ => ⟨rfl,rfl⟩) Element.certify?)

def zeroed := rule "Vive.Core.Reference.Library.PackedKey.Zero.spec"
  "Any byte count that fits a word" "Allocates a fresh key with zero-filled data and the requested byte count"
  "Refuses a denied allocation" allocation constant Zero.spec
  (Forward.read? 2 (fun _ => ⟨rfl,rfl⟩) Zero.certify?)

omit [DecidableEq Instr] in
private theorem fromSize : Forward.Width From.spec 4 := by
  intro x;unfold From.spec;split <;>exact ⟨rfl,rfl⟩

def fromBytes := rule "Vive.Core.Reference.Library.PackedKey.From.spec"
  "A backed byte view whose length fits a word and any offset and count words"
  "Packs the requested byte window into a fresh owner using big-endian words with zero padding"
  "Refuses an invalid window before allocation or a denied allocation" allocation
  "number of complete eight-byte packets requested" From.spec (Forward.read? 4 fromSize From.certify?)

private def exactSize := "A packed key with exactly ceil(byte count / 8) words"
private def editFrame := "Preserves all other bytes, padding, length, owner identity and memory"

private def grow := rule "Vive.Core.Reference.Library.PackedKey.Grow.Request.spec" exactSize
  "Increases the byte count to the requested size if larger. New words are zeroed. With zero padding, all newly exposed bytes are zero"
  "Refuses denied growth without changing the key"
  "Keeps existing bytes and the modeled owner identity. Requests only additional words" constant
  Grow.Request.spec (Forward.read? 2 (fun _ => ⟨rfl,rfl⟩) Grow.certify?)

private def setByte := rule "Vive.Core.Reference.Library.PackedKey.SetByte.Input.spec" exactSize
  "Replaces the indexed byte" "Refuses an out-of-range index or a byte greater than 255 without changing the key"
  editFrame constant SetByte.Input.spec (Forward.read? 3 (fun _ => ⟨rfl,rfl⟩) SetByte.certify?)

private def storePrefix := rule "Vive.Core.Reference.Library.PackedKey.Edit.Request.spec" exactSize
  "Stores the leading bytes of the supplied big-endian word at the requested offset, including across a word boundary"
  "Refuses a count greater than eight or an out-of-range destination without changing the key"
  editFrame constant Edit.Request.spec Edit.certify?

private def member (kind : Member.Kind) (hit : String) : Contract :=
  rule "Vive.Core.Reference.Library.PackedKey.Member.spec"
    ("A backed byte query with length fitting a word. A valid set of distinct packed keys with " ++
      "ceil(byte count / 8) words each. Matching compares the zero-padded query words and byte counts")
    hit
    "Refuses an absent key without changing the set or memory"
    "Keeps the byte query, capacity and all other residents" "2 × query words + (1 + query words) × skipped chain members"
    (Member.spec kind) (Member.certify? kind)

def get (graph : Option Checked) : Registry
  | name,[] => do
    match name with
    | "packed_copy_range" => return Copy.rule
    | "packed_write" => return Export.fullRule
    | "packed_write_prefix" => return Export.prefixRule
    | "packed_starts_with" => return Starts.rule
    | "packed_ascii_end" => return Ascii.rule
    | "packed_len" => return length
    | "packed_get" => return element
    | "packed_zeroed" => return zeroed
    | "packed_from" => return fromBytes
    | "packed_bytes_hash" => return hash
    | "packed_eq_bytes" => return equal
    | "packed_prefix_word" => return Prefix.rule
    | "packed_grow" => return grow
    | "packed_set" => return setByte
    | "packed_store_prefix" => return storePrefix
    | "set_get_bytes" => return member .get "Lends the original resident, preserving the set and memory"
    | "set_take_bytes" => return member .take "Transfers the original resident and recycles its slot, preserving memory"
    | "set_erase_bytes" => return member .erase "Releases the original resident and recycles its slot"
    | _ => none
  | name,types => Map.get graph name types

end Vive.Core.Reference.Library.PackedKey.Methods
