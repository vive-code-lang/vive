-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

def get : Registry
  | "packed_bytes_hash",[] => some hash
  | "packed_eq_bytes",[] => some equal
  | _,_ => none

end Vive.Core.Reference.Library.PackedKey.Methods
