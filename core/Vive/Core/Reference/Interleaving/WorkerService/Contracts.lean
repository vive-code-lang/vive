-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Control

/-! # Interpreting named provider and payload assumptions -/
namespace Vive.Core.Reference.Interleaving.WorkerService

open Effects
open Effects.Control (Contracts)

def listed (names : List String) (d : Proc) := d.providerEffect.isNone && names.contains d.sourceName

def immediate (d : Proc) : Effects.Provider := ⟨d.sourceName,none,.immediate,none⟩

def supplement (names : List String) : Contracts where
  effect d := if listed names d then some (immediate d) else d.providerEffect

def agreeing (origins : List (String × Control.Name)) :=
  origins.filter fun (label,entry) => entry != .opaque && origins.all (fun (other,n) => label != other || n == entry)

def carrying (base : Contracts) (entries : List (String × Control.Name)) := {base with batches := some entries}

def supplemental (names : List String) : Contracts :=
  if names.isEmpty then Proc.providerEffect else supplement names

abbrev Payloads := List (String × Effects.Control.Name)

def model (names : List String) (carry : Option Payloads) :=
  match carry with
  | none => supplemental names
  | some data => carrying (supplemental names) data

end Vive.Core.Reference.Interleaving.WorkerService
