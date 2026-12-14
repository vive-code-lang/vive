-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Set.Methods
import Vive.Core.Reference.Library.PackedKey.Map
import Vive.Core.Reference.Library.PackedKey.From.Read
import Vive.Core.Reference.Library.PackedKey.Element.Read
import Vive.Core.Reference.Library.PackedKey.Length
import Vive.Core.Reference.Library.PackedKey.Starts.Read
import Vive.Core.Reference.Library.PackedKey.Ascii.Read
import Vive.Core.Reference.Library.PackedKey.Export.All
import Vive.Core.Reference.Library.PackedKey.Copy.Read
import Vive.Core.Reference.Library.PackedKey.Edits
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
  "Returns one exactly when the stored words and byte count equal those of the packed query"
  "Always succeeds" frame unit
  BytesMatch.spec (Forward.total? 3 (fun _ => ⟨rfl,rfl⟩) (fun _ => rfl) BytesMatch.certify?)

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

def get (graph : Option Checked) : Registry
  | "packed_copy_range",[] => some Copy.rule
  | "packed_write",[] => some Export.fullRule
  | "packed_write_prefix",[] => some Export.prefixRule
  | "packed_starts_with",[] => some Starts.rule
  | "packed_ascii_end",[] => some Ascii.rule
  | "packed_len",[] => some length
  | "packed_get",[] => some element
  | "packed_zeroed",[] => some zeroed
  | "packed_from",[] => some fromBytes
  | "packed_bytes_hash",[] => some hash
  | "packed_eq_bytes",[] => some equal
  | "packed_prefix_word",[] => some Prefix.rule
  | name,types => Edits.get name types <|> Map.get graph name types <|> Set.get name types

end Vive.Core.Reference.Library.PackedKey.Methods
