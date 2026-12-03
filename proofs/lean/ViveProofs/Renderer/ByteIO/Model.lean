-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteIO.Order

/-! Unsigned C element operations after preprocessing. An address
    denotes the start of a live byte range in ordinary memory. -/
namespace ViveProofs.Renderer.ByteIO
open Vive.Core

/-- Host order, if exposed by the preprocessor, and target support
    for the fixed-width byte-swap builtins. -/
structure Host where
  big : Option Bool
  bswap : Bool
  deriving DecidableEq, Repr

inductive Width where
  | w16 | w32 | w64
  deriving DecidableEq, Repr, BEq

def Width.bytes : Width → Nat
  | .w16 => 2
  | .w32 => 4
  | .w64 => 8

def Width.ofBytes? : Nat → Option Width
  | 2 => some .w16
  | 4 => some .w32
  | 8 => some .w64
  | _ => none

structure Word where
  width : Width
  big : Bool
  deriving DecidableEq, Repr

structure Copy where
  width : Width
  big : Bool
  swapped : Bool
  deriving DecidableEq, Repr

/-- Dispatch according to the VV_LITTLE_WORD and VV_BIG_WORD
    definitions in the native runtime. -/
def Host.select (host : Host) (alternative : Option Word) : Option Copy := do
  let word ← alternative
  let big ← host.big
  if big == word.big then return ⟨word.width,big,false⟩
  if host.bswap then return ⟨word.width,big,true⟩
  none

def Copy.order (copy : Copy) := if copy.swapped then !copy.big else copy.big

theorem selected (h : Host.select host alt = some copy) :
    alt = some ⟨copy.width,copy.order⟩ ∧ host.big = some copy.big ∧ (copy.swapped → host.bswap) := by
  unfold Host.select at h
  obtain ⟨word,used,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨big,env,h⟩ := Option.bind_eq_some.mp h
  rcases word with ⟨width,order⟩
  cases b : host.bswap <;> cases big <;> cases order <;>
    simp [b] at h <;> cases h <;> simp [Copy.order,used,env,b]

def Copy.convert (copy : Copy) (n : Nat) :=
  if copy.swapped then swap copy.width.bytes n else n

/-- Copy an unsigned object from the address, convert its byte order,
    then promote it to uint64_t. -/
def Copy.load (copy : Copy) (input : List UInt8) :=
  (copy.convert (decode copy.big input)).toUInt64

/-- Narrow to the local unsigned type, convert its order and copy
    the complete object representation to the destination. -/
def Copy.store (copy : Copy) (value : UInt64) :=
  let n := copy.width.bytes
  encode copy.big n (copy.convert (value.toNat % 256^n))

theorem Copy.load_eq (copy : Copy) (size : bytes.length = copy.width.bytes) :
    copy.load bytes = (decode copy.order bytes).toUInt64 := by
  unfold Copy.load Copy.convert Copy.order
  cases copy.swapped <;> simp [←size,swap_decode]

theorem Copy.store_eq (copy : Copy) (value : UInt64) :
    copy.store value = encode copy.order copy.width.bytes value.toNat := by
  unfold Copy.store Copy.convert Copy.order
  cases copy.swapped <;> simp [encode_swap,encode_mod]

structure Lane where
  index : Nat
  shift : Nat
  deriving DecidableEq, Repr

structure Program where
  lanes : List Lane
  alternative : Option Word
  deriving DecidableEq, Repr

def sample (n : Nat) (bytes : Nat → UInt8) : List UInt8 := List.ofFn fun i : Fin n => bytes i.val

@[simp] theorem sample_length (bytes : Nat → UInt8) : (sample n bytes).length = n := by simp [sample]

/-- The portable expression first casts each octet to uint64_t. -/
def assemble (lanes : List Lane) (bytes : Nat → UInt8) : UInt64 :=
  lanes.foldl (fun value lane => value ||| ((bytes lane.index).toUInt64 <<< lane.shift.toUInt64)) 0

def Program.read (p : Program) (host : Host) (bytes : Nat → UInt8) : UInt64 :=
  match host.select p.alternative with
  | some copy => copy.load (sample copy.width.bytes bytes)
  | none => assemble p.lanes bytes

/-- Physical writes expressed as a list of address-relative byte
    updates, including the final contents of a memcpy destination. -/
def Program.write (p : Program) (host : Host) (value : UInt64) : List (Nat × UInt8) :=
  match host.select p.alternative with
  | some copy => (copy.store value).zipIdx.map Prod.swap
  | none => p.lanes.map fun lane => (lane.index, (value >>> lane.shift.toUInt64).toUInt8)

/-- The byte addresses of the operations on the live input or output.
    The list for a memcpy describes its extent in increasing order. -/
def Program.addresses (p : Program) (host : Host) :=
  (host.select p.alternative).elim (p.lanes.map Lane.index) (fun copy => List.range copy.width.bytes)

end ViveProofs.Renderer.ByteIO
