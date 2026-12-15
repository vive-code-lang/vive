-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Values
import Vive.C.Storage.Layout

/-!
# Object representations and pointers with allocation identity

An address records a live allocation, the boundary of its current array
or subobject and a byte position. Arithmetic may reach the one-past
address. A typed read needs a complete object at its position. Bytes
of a pointer carry their allocation identity through struct copies and
through memory operations. Integer bytes use little-endian order.
-/
namespace Vive.C.Storage
open Scalar (Number)

inductive Base where
  | null
  | automatic (slot life : Nat) (ty : Ty)
  | elements (allocation : Nat)
  | owned (allocation : Nat)
  | literal (bytes : Array UInt8)
  | table (worker : String) (site : Nat) (bytes : Array UInt8)
  deriving DecidableEq, Repr

structure Address where
  base : Base
  start : Nat
  stop : Nat
  pos : Nat
  deriving DecidableEq, Repr

def Address.whole (base : Base) (length : Nat) : Address := ⟨base,0,length,0⟩
def Address.null : Address := .whole .null 0

def Address.add (a : Address) (offset : Int) : Option Address := do
  let value := a.pos + offset
  guard (a.base != .null && a.start ≤ value && value ≤ a.stop)
  return {a with pos := value.toNat}

def Address.part (a : Address) (k size : Nat) : Option Address := do
  let p := a.pos+k
  guard (a.base != .null && a.start ≤ p && p+size ≤ a.stop)
  return ⟨a.base,p,p+size,p⟩

def Address.access (a : Address) (t : Layout) :=
  a.base != .null && a.start ≤ a.pos && a.pos+t.size ≤ a.stop && a.pos % t.align == 0

structure Location where
  ty : Ty
  addr : Address
  readOnly : Bool := false
  deriving DecidableEq, Repr

def Location.member (ts : Types) (l : Location) (name : String) : Option Location := do
  let f ← ts.field l.ty name
  return ⟨f.ty,← l.addr.part f.offset (← ts.size f.ty),l.readOnly⟩

def Location.index (ts : Types) (l : Location) (i : Int) : Option Location := do
  return {l with addr := ← l.addr.add (i * (← ts.size l.ty))}

inductive Byte where
  | unset
  | bits (byte : UInt8)
  | fragment (addr : Address) (i : Nat)
  deriving DecidableEq, Repr

abbrev Data := Array Byte

def blank (n : Nat) : Data := Array.replicate n .unset

def patch (base : Data) (off : Nat) (part : Data) : Option Data := do
  guard (off+part.size ≤ base.size)
  if part.size == base.size then return part
  return base.extract 0 off ++ part ++ base.extract (off+part.size) base.size

inductive Value where
  | number (n : Number)
  | pointer (loc : Location)
  | object (name : String) (data : Data)
  deriving DecidableEq, Repr

def Value.word (v : UInt64) : Value := .number ⟨.u64,v.toNat⟩
def Value.nat (v : Nat) : Value := .word v.toUInt64
def Value.bool (v : Bool) : Value := .number (Scalar.truth v)
def Value.null : Value := .pointer ⟨.void,.null,false⟩

def Value.asNumber : Value → Option Number
  | .number x => some x
  | _ => none

def Value.asWord (x : Value) : Option UInt64 := do return Core.intWord (← x.asNumber).val
def Value.asNat (x : Value) : Option Nat := x.asWord.map UInt64.toNat

def Value.asPointer : Value → Option Location
  | .pointer p => some p
  | _ => none

def Value.truth : Value → Option Bool
  | .number x => some (x.val != 0)
  | .pointer l => some (l.addr.base != .null)
  | _ => none

def Form.convert (f : Form) (ts : Types) (v : Value) (explicit_ : Bool) : Option Value := do
  match f,v with
  | .number t,.number x => return .number (Scalar.converted t x.val)
  | .pointer ty ro,.pointer src =>
    let compatible := ts.same ty src.ty || ty == .void || src.ty == .void
    guard (explicit_ || (compatible && (ro || !src.readOnly)))
    if let some shape := ts.layout ty then guard (src.addr.pos % shape.align == 0)
    return .pointer ⟨ty,src.addr,ro⟩
  | .record ty _,.object name _ => if name == ty then return v else none
  | _,_ => none

def Value.convert (ts : Types) (target : Ty) (v : Value) (explicit_ : Bool := false) : Option Value := do
  (← ts.layout target).form.convert ts v explicit_

def encodeNumber (n : Number) (len : Nat) : Data :=
  let pattern := n.ty.pattern n.val
  Array.ofFn (fun k : Fin len => .bits (pattern >>> (8*k.val)).toUInt8)

/-- The scalar word fits one carrier. Keep the general representation for
    other widths and lengths, including the 128-bit extension. -/
private def encodeCarrier (n : Number) (len : Nat) : Data :=
  if n.ty.bits = 64 ∧ len ≤ 8 then
    let word := Core.intWord n.val
    Array.ofFn (fun k : Fin len => .bits ((word >>> (8*k.val).toUInt64).toUInt8))
  else encodeNumber n len

@[csimp] private theorem encode_eq_carrier : encodeNumber = encodeCarrier := by
  funext n len
  unfold encodeCarrier
  split
  · rename_i h
    unfold encodeNumber
    apply congrArg Array.ofFn
    funext i
    have fit : 8*i.val < 64 := by have := i.isLt; omega
    have hword : (Core.intWord n.val).toNat = n.ty.pattern n.val := by
      simp [Core.intWord,Scalar.CType.pattern,h.1]
      omega
    apply congrArg Byte.bits
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8,UInt64.toNat_shiftRight,hword,
      UInt64.toNat_ofNat_of_lt' (by omega : 8*i.val < 2^64),Nat.mod_eq_of_lt fit]
    rfl
  · rfl

def decodeNumber (t : Scalar.CType) (data : Data) : Option Number := do
  let value ← data.foldrM (fun b n => do
    let .bits bits := b | none
    return n*256+bits.toNat) 0
  guard (t != .boolean || value ≤ 1)
  return Scalar.converted t value

def encodeAddress (a : Address) : Data := Array.ofFn (fun i : Fin 8 => .fragment a i.val)

def decodeAddress (data : Data) : Option Address := do
  let .fragment addr 0 ← data[0]? | none
  guard (data == encodeAddress addr)
  return addr

def encode (ts : Types) (ty : Ty) (v : Value) : Option Data := do
  let ⟨size,_,form⟩ ← ts.layout ty
  match ← form.convert ts v false with
  | .number n => return encodeNumber n size
  | .pointer l => return encodeAddress l.addr
  | .object _ data => guard (data.size == size); return data

def decode (ts : Types) (ty : Ty) (data : Data) : Option Value := do
  let shape ← ts.layout ty
  guard (data.size == shape.size)
  match shape.form with
  | .number t => return .number (← decodeNumber t data)
  | .pointer t ro => return .pointer ⟨t,← decodeAddress data,ro⟩
  | .record name _ => return .object name data
  | .array .. => none

/-- C initializes each member and the first arm of a trailing union.
    Address fragments represent null pointers. Padding remains unknown. -/
private def zeroData (ts : Types) : Nat → Ty → Option Data
  | 0,_ => none
  | depth+1,ty => do
    let shape ← ts.layout ty
    match shape.form with
    | .number _ => return Array.replicate shape.size (.bits 0)
    | .pointer .. => return encodeAddress .null
    | .array elem n => return (Array.replicate n (← zeroData ts depth elem)).flatten
    | .record _ fields =>
      let mut data := blank shape.size
      let mut limit := 0
      for f in fields do
        if f.offset < limit then break
        let bytes ← zeroData ts depth f.ty
        data ← patch data f.offset bytes
        limit := f.offset + bytes.size
      return data

def Value.zero (ts : Types) (name : String) : Option Value := do
  decode ts (.named name) (← zeroData ts ts.nesting (.named name))

def Value.record (ts : Types) (name : String) (parts : List Value) : Option Value := do
  let ⟨size,_,.record _ fs⟩ ← ts.layout (.named name) | none
  guard (fs.length == parts.length)
  let data ← (fs.zip parts).foldlM (fun acc (f,v) => do patch acc f.offset (← encode ts f.ty v))
    (blank size)
  return .object name data

def Value.field (ts : Types) (v : Value) (field : String) : Option Value := do
  let .object name data := v | none
  let f ← ts.field (.named name) field
  decode ts f.ty (data.extract f.offset (f.offset+(← ts.size f.ty)))

theorem Address.add_bounds {a : Address} (h : a.add d = some next) :
    a.start ≤ next.pos ∧ next.pos ≤ a.stop ∧ (next.pos : Int) = (a.pos : Int)+d := by
  unfold Address.add at h
  simp only [guard, Bool.and_eq_true, decide_eq_true_eq] at h
  split at h
  · cases h
    dsimp
    omega
  · contradiction

theorem address_intact (h : decodeAddress bytes = some a) : bytes = encodeAddress a := by
  unfold decodeAddress at h
  obtain ⟨first,_,h⟩ := Option.bind_eq_some.mp h
  split at h <;> try contradiction
  simp only [guard,beq_iff_eq] at h
  split at h
  · cases h; assumption
  · contradiction

end Vive.C.Storage

