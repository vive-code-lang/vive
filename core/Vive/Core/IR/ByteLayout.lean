-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result
import Vive.IEEE.Format
import Vive.SourceSlots.Names

namespace Vive.Core

inductive ByteLayout where
  | u8 | u16le | u16be | u24le | u24be | u32le | u32be | u48le | u48be | u64le | u64be
  deriving BEq, Repr, Inhabited, DecidableEq

def ByteLayout.bytes : ByteLayout → Nat
  | .u8 => 1 | .u16le | .u16be => 2 | .u24le | .u24be => 3
  | .u32le | .u32be => 4 | .u48le | .u48be => 6 | .u64le | .u64be => 8

def ByteLayout.maxValue (layout : ByteLayout) : UInt64 :=
  0xffffffffffffffff >>> ((8 - layout.bytes) * 8).toUInt64

def ByteLayout.bigEndian : ByteLayout → Bool
  | .u16be | .u24be | .u32be | .u48be | .u64be => true | _ => false

def ByteLayout.parse : String → Result ByteLayout
  | "u8" => .ok .u8 | "u16le" => .ok .u16le | "u16be" => .ok .u16be
  | "u24le" => .ok .u24le | "u24be" => .ok .u24be
  | "u32le" => .ok .u32le | "u32be" => .ok .u32be
  | "u48le" => .ok .u48le | "u48be" => .ok .u48be
  | "u64le" => .ok .u64le | "u64be" => .ok .u64be
  | s => .error s!"unknown byte layout '{s}'"

def ByteLayout.spelling (layout : ByteLayout) : String :=
  if layout == .u8 then "u8"
  else "u" ++ toString (8 * layout.bytes) ++ (if layout.bigEndian then "be" else "le")

/-- A canonical carrier name retains its declaration identity in transport.
    Its members belong to the declaration, just as record fields do. -/
def PackedName.accept (s : String) :=
  SourceSlots.symbol s && s != "array" && (ByteLayout.parse s).toOption.isNone &&
    !["f32le","f32be","f64le","f64be"].contains s

abbrev PackedName := {s : String // PackedName.accept s}

def PackedName.ofDeclaration? (s : String) : Option PackedName :=
  if h : PackedName.accept s then some ⟨s,h⟩ else none

/-- The interpretation of a byte descriptor. Named layouts retain byte units. -/
inductive PackedFormat where
  | integer (layout : ByteLayout)
  | floating (precision : IEEE.Precision) (bigEndian : Bool)
  | packet (name : PackedName)
  deriving Inhabited, Repr, DecidableEq

def PackedFormat.scalar? : String → Option PackedFormat
  | "f32le" => some (.floating .binary32 false)
  | "f32be" => some (.floating .binary32 true)
  | "f64le" => some (.floating .binary64 false)
  | "f64be" => some (.floating .binary64 true)
  | n => (ByteLayout.parse n).toOption.map PackedFormat.integer

def PackedFormat.parse? (text : String) : Option PackedFormat :=
  if h : PackedName.accept text then some (.packet ⟨text,h⟩) else scalar? text

def PackedFormat.isPacket : PackedFormat → Bool
  | .packet .. => true
  | _ => false

def PackedFormat.spelling : PackedFormat → String
  | .packet name => name.val
  | .integer layout => layout.spelling
  | .floating p b => p.spelling ++ if b then "be" else "le"

instance : Hashable PackedFormat := ⟨fun f => hash f.spelling⟩

def PackedFormat.layout : PackedFormat → ByteLayout
  | .packet _ => .u8
  | .integer raw => raw
  | .floating .binary32 b => if b then .u32be else .u32le
  | .floating .binary64 b => if b then .u64be else .u64le

def PackedFormat.precision : PackedFormat → Option IEEE.Precision
  | .integer _ | .packet _ => none
  | .floating p _ => some p

end Vive.Core
