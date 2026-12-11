-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Objects.Compile

namespace Vive.C.Objects
open Scalar (Number Place Expr)

/-- A pointer names its allocation and carries a byte displacement.
    A descriptor's length counts elements of its declared type. -/
structure View where
  region : Nat
  start : UInt64
  length : UInt64
  deriving Repr, DecidableEq

def View.position (v : View) (i : UInt64) (width : Nat) := v.start + i * width.toUInt64

def View.window (v : View) (base off count : UInt64) (width alignment : Nat) : Option View :=
  if off > v.length || count > (v.length - off) / width.toUInt64 ||
    (count != 0 && (base + v.start + off) % alignment.toUInt64 != 0) then none
  else some ⟨v.region,if count == 0 then v.start else v.start + off,count⟩

def View.opening (v : View) (base off count : UInt64) (width alignment : Nat) (mode : Core.ObjectShape.OpenMode) : Option View :=
  if mode = .fromBytes then v.window base off count width alignment
  else if off > v.length || count > v.length - off then none
  else if mode = .toBytes ∧ count > (2^64-1 : Nat).toUInt64 / width.toUInt64 then none
  else some ⟨v.region,if count == 0 then v.start else v.position off width,
    if mode = .toBytes then count * width.toUInt64 else count⟩

def View.project (v : View) (i : UInt64) (width offset count : Nat) : View :=
  ⟨v.region, v.position i width + offset.toUInt64, count.toUInt64⟩

def buffer (n : Nat) (f : Nat → UInt8) : ByteArray := ⟨Array.ofFn (fun i : Fin n => f i)⟩

@[simp] theorem buffer_size : (buffer n f).size = n := by simp [buffer,ByteArray.size]

theorem buffer_byte (h : i < n) : (buffer n f).data[i]? = some (f i) := by
  simp [buffer,h]

def encode (n : Nat) (raw : UInt64) := buffer n fun i => (raw >>> (8*i).toUInt64).toUInt8

/-- Initialize a scalar temporary with a C assignment. The target
    narrows signed integers by selecting the low representation bits. -/
def Storage.assign (storage : Storage) (v : Number) : ByteArray :=
  let bits := match storage with
    | .flag => if v.val == 0 then 0 else 1
    | .integer rep => Core.intWord ((Scalar.CType.fixed rep).convert v.val)
  encode storage.width bits

/-- Exterior C bindings. The elements used in an array.fill assignment
    may have arbitrary by-value type. The temporary buffer starts with
    arbitrary bytes, including at every position of structure padding. -/
structure Inputs (α : Type) where
  vars : Scalar.Lookup
  descriptor : Place → Option View
  aggregate : Place → Option ByteArray
  element : Place → Option α
  address : Nat → UInt64
  uninitialized : Nat → UInt8 := fun _ => 0

def Inputs.word (env : Inputs α) (e : Expr) : Option UInt64 := do
  let n ← e.eval env.vars
  guard (0 ≤ n.val && n.val < 2^64)
  return Core.intWord n.val

def Inputs.bytes (env : Inputs α) (src : Place) : Option Storage → Option ByteArray
  | none => env.aggregate src
  | some t => ((Expr.load (.outer src)).eval env.vars).map t.assign

inductive Assignment (α : Type) where
  | array (items : List α)
  | inline (bytes : ByteArray)
  | descriptor (v : View)

structure Exit (α : Type) where
  ok : Bool
  target : String
  publish : Option (Place × Assignment α)
  regions : Array ByteArray

def refuse (mem : Array ByteArray) (no : String) : Exit α := ⟨false,no,none,mem⟩

def assign (mem : Array ByteArray) (yes : String) (dst : Place) (value : Assignment α) : Exit α :=
  ⟨true,yes,some (dst,value),mem⟩

def save (mem : Array ByteArray) (yes : String) (i : Nat) (bytes : ByteArray) : Exit α :=
  ⟨true,yes,none,mem.set! i bytes⟩

end Vive.C.Objects
