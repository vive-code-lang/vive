-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Types

/-! Slot mode words shared by the physical and braced header readers. -/
namespace Vive.Source

def SlotMode.marker? (word : String) : Option SlotMode :=
  if word == "val" then some .value else if word == "read" then some .read else none

def SlotMode.words (mode : SlotMode) (slot : String) : List String :=
  match mode with
  | .place => [slot]
  | .read => ["read",slot]
  | .value => ["val",slot]

def Signature.hasReads (s : Signature) := s.entry.any fun
  | .slot f => f.mode == .read
  | _ => false

end Vive.Source
