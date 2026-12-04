-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Runs.Registry
import Vive.C.Resources.Runs.Lookup
import Vive.C.Resources.Header
import Vive.C.Resources.Execute

/-! Read the membership mask from the descriptor’s actual used pointer.
The zero-population guard bypasses every read, including through a
null metadata pointer, before the final release. -/
namespace Vive.C.Resources.Runs

open Metadata (Bytes Order)

abbrev Backing := Nat → Option Bytes

def setFlags (s : Storage) (ptr : Nat) (flags : List Bool) := {s with phase := .slots (some ptr) flags}

def prepare (lib : Library) (order : Order) (backing : Backing) (payload : Payload) : Option Payload := do
  let .storage s cells := payload | none
  if s.len = 0 then return payload
  let .slots (some ptr) _ := s.phase | none
  let mem ← backing ptr
  return .storage (setFlags s ptr (mask lib order mem s.capacity)) cells

inductive StoredPayload (order : Order) (backing : Backing) : Payload → Payload → Prop where
  | vacant (empty : s.len = 0) : StoredPayload order backing (.storage s xs) (.storage s xs)
  | used (slots : s.phase = .slots (some ptr) contents) (mem : backing ptr = some bytes)
      (nonempty : s.len ≠ 0) (fit : s.capacity < 2^64) (stored : Encodes order s.capacity bytes im) :
      StoredPayload order backing (.storage s xs) (.storage (setFlags s ptr (im.mask s.capacity)) xs)

theorem recover (h : StoredPayload order backing raw decoded) : prepare expected order backing raw = some decoded := by
  cases h with
  | vacant empty => simp [prepare,empty]
  | used slots mem nonempty fit stored => simp [prepare,slots,mem,nonempty,exact_mask stored fit]

def input (header : String) (r : Registry) (alias sym : String) (order : Order) (backing : Backing) (raw : Payload) :=
  if (endpoint r alias sym).isSome then (parse header).bind fun lib => prepare lib order backing raw
  else some raw

def Encoded (r : Registry) (alias sym : String) (order : Order) (backing : Backing) (raw decoded : Payload) :=
  if (endpoint r alias sym).isSome then StoredPayload order backing raw decoded else raw = decoded

theorem prepared (runtime : checked text) (valid : Encoded r alias sym order backing raw decoded) :
    input text r alias sym order backing raw = some decoded := by
  unfold input Encoded at *
  split at valid
  · rename_i seen
    simp [seen,parsed runtime,recover valid]
  · rename_i no
    simp [no,valid]

def steps (text : String) (r : Registry) (order : Order) (m : Backing) (ty sym : String) (x : Payload) := do
  let stores ← Header.read text
  let plan ← resolve r ty sym
  plan.runBy stores.link (← input text r ty sym order m x)

end Vive.C.Resources.Runs
