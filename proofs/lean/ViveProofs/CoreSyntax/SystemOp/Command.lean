-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Decode.Words
import ViveProofs.CoreSyntax.Physical.Word
import ViveProofs.CoreSyntax.Header.Names

/-! Physical operand roles and opcodes of the documented System
    primitives. Binary and comparison spellings select their
    corresponding word operation in the real decoder. -/
namespace ViveProofs.CoreSyntax.SystemOp
open Vive.Core
open Check (OperandScope resolveOp)

inductive BinaryCode : String → IR.Bin → Prop where
  | add : BinaryCode "add" .add
  | sub : BinaryCode "sub" .sub
  | mul : BinaryCode "mul" .mul
  | band : BinaryCode "and" .band
  | bor : BinaryCode "or" .bor
  | xor : BinaryCode "xor" .xor
  | shl : BinaryCode "shl" .shl
  | shr : BinaryCode "shr" .shr

theorem BinaryCode.read_iff : IR.Bin.common? w = some op ↔ BinaryCode w op := by
  constructor
  · intro h
    unfold IR.Bin.common? at h
    split at h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

inductive CompareCode : String → IR.Cmp → Prop where
  | eq : CompareCode "eq" .eq
  | lt : CompareCode "lt" .lt
  | le : CompareCode "le" .le

theorem CompareCode.read_iff : IR.Cmp.parse? w = some op ↔ CompareCode w op := by
  constructor
  · intro h
    unfold IR.Cmp.parse? at h
    split at h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

structure Operator (code : String → α → Prop) where
  name : String
  value : α
  found : code name value

abbrev Binary := Operator BinaryCode
abbrev Comparison := Operator CompareCode

def binaries := ["add","sub","mul","and","or","xor","shl","shr"]
def comparisons := ["eq","lt","le"]

theorem binary_iff : (∃ op : Binary, w = op.name) ↔ w ∈ binaries := by
  constructor
  · rintro ⟨⟨_,_,h⟩,rfl⟩
    cases h <;> simp [binaries]
  · intro h
    simp [binaries] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨_,_,BinaryCode.read_iff.mp rfl⟩,rfl⟩

theorem cmp_iff : (∃ op : Comparison, w = op.name) ↔ w ∈ comparisons := by
  constructor
  · rintro ⟨⟨_,_,h⟩,rfl⟩
    cases h <;> simp [comparisons]
  · intro h
    simp [comparisons] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨⟨_,_,CompareCode.read_iff.mp rfl⟩,rfl⟩

inductive Command where
  | set (dst x : String)
  | ctz (dst x : String)
  | alloc (dst x : String)
  | grow (dst x : String)
  | binary (op : Binary) (dst x y : String)
  | cmp (op : Comparison) (x y : String)
  | load (dst src x : String)
  | store (dst x y : String)
  | copy (dst d src s count : String)
  | move (src dst : String)
  | release (owner : String)
  | clear (slot : String)
  | save (slot x : String)
  | restore (dst slot : String)
  | cleanup

inductive Role where
  | name | value | decimal

def Command.opcode : Command → String
  | .set _ _ => "set"
  | .ctz _ _ => "ctz"
  | .alloc _ _ => "alloc"
  | .grow _ _ => "grow"
  | .binary op _ _ _ => op.name
  | .cmp op _ _ => op.name
  | .load _ _ _ => "load"
  | .store _ _ _ => "store"
  | .copy _ _ _ _ _ => "copy"
  | .move _ _ => "move"
  | .release _ => "release"
  | .clear _ => "clear"
  | .save _ _ => "save"
  | .restore _ _ => "restore"
  | .cleanup => "cleanup"

def Command.fields : Command → List (Role × String)
  | .set dst x => [(.name,dst),(.value,x)]
  | .ctz dst x => [(.name,dst),(.value,x)]
  | .alloc dst x => [(.name,dst),(.value,x)]
  | .grow dst x => [(.name,dst),(.value,x)]
  | .binary _ dst x y => [(.name,dst),(.value,x),(.value,y)]
  | .cmp _ x y => [(.value,x),(.value,y)]
  | .load dst src x => [(.name,dst),(.name,src),(.value,x)]
  | .store dst x y => [(.name,dst),(.value,x),(.value,y)]
  | .copy dst d src s count => [(.name,dst),(.decimal,d),(.name,src),(.decimal,s),(.decimal,count)]
  | .move src dst => [(.name,src),(.name,dst)]
  | .release owner => [(.name,owner)]
  | .clear slot => [(.name,slot)]
  | .save slot x => [(.name,slot),(.decimal,x)]
  | .restore dst slot => [(.name,dst),(.name,slot)]
  | .cleanup => []

def Command.words (c : Command) := c.opcode :: c.fields.map Prod.snd

def Scalar (w : String) := ∃ v : UInt64, Physical.Numeral w v.toNat
def Decimal (w : String) := ∃ n, Text.Natural w n ∧ n < 2^64

def Role.accepts : Role → String → Prop
  | .name, w => Header.Name w
  | .value, w => Header.Name w ∨ Scalar w
  | .decimal, w => Header.Name w ∨ Decimal w

def Command.valid (c : Command) := ∀ v ∈ c.fields, v.1.accepts v.2

def Form (ws : List String) := ∃ c : Command, ws = c.words ∧ c.valid

end ViveProofs.CoreSyntax.SystemOp
