-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Types

/-! Slot modes and spawn bounds for Core and Surface procedure headers. -/
namespace Vive.Source

def splitSpawn (words : List String) : Option Bool × List String :=
  let bound := match words.getLast? with
    | some "!{spawn}" => some true
    | some "!{}" => some false
    | _ => none
  (bound,if bound.isSome then words.dropLast else words)

def SlotMode.marker? (word : String) : Option SlotMode :=
  if word == "val" then some .value
  else if word == "read" then some .read
  else if word == "edit" then some .edit
  else none

def SlotMode.words (mode : SlotMode) (slot : String) : List String :=
  match mode with
  | .place => [slot]
  | .read => ["read",slot]
  | .edit => ["edit",slot]
  | .value => ["val",slot]

def SlotMode.explicitAccess (mode : SlotMode) := mode == .read || mode == .edit

def Signature.hasAccessModes (s : Signature) := s.entry.any fun
  | .slot f => f.mode.explicitAccess
  | _ => false

end Vive.Source
