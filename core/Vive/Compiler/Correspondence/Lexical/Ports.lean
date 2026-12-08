-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Request
import Vive.Core.FieldSlice

/-! The source environment binds incoming views by name. A word view
    denotes its ordered elements. A byte view denotes a half-open interval
    of an external region or immutable bytes. A write requires external
    storage, an in-bounds index and a value that fits in one byte. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

inductive Medium where
  | words
  | bytes
  deriving Repr, DecidableEq, Inhabited

def Medium.ofView : Surface.ViewKind → Medium
  | .words => .words
  | _ => .bytes

inductive Borrow where
  | words (xs : Subarray UInt64)
  | bytes (slice : ByteView)

def Borrow.medium : Borrow → Medium
  | .words _ => .words
  | .bytes _ => .bytes

def Borrow.encode : Borrow → Value
  | .words xs => .span xs
  | .bytes b => .byteView b

def Borrow.size : Borrow → Nat
  | .words xs => xs.size
  | .bytes b => b.length

def Borrow.slice : Borrow → Nat → Nat → Option Borrow
  | .words xs,start,size => (Span.project xs start size).map .words
  | .bytes b,start,size => (b.window start size).map .bytes

def Borrow.between (b : Borrow) (lo hi : UInt64) :=
  if lo.toNat ≤ hi.toNat then b.slice lo.toNat (hi.toNat-lo.toNat) else none

theorem Borrow.between_iff {b : Borrow} :
    b.between lo hi = some v ↔ lo.toNat ≤ hi.toNat ∧ b.slice lo.toNat (hi.toNat-lo.toNat) = some v := by
  unfold between; split <;> simp_all; omega

abbrev Roots := String → Option Borrow

def Roots.empty : Roots := fun _ => none

def retained (roots : Roots) (name : String) (kind : Medium) (place : Option (Option Value)) :=
  ∃ v, roots name = some v ∧ v.medium = kind ∧ place = some (some v.encode)

structure Port where
  name : String
  medium : Medium
  slot : Nat
  deriving Repr, DecidableEq

abbrev Ports := List Port

def Ports.hold (ps : Ports) (roots : Roots) (slots : Slots) :=
  ∀ p ∈ ps, retained roots p.name p.medium slots[p.slot]?

@[simp] theorem Ports.no_ports : hold [] env slot := by simp [hold]

abbrev EffectResult := Option Packet × Memory

def readPacked (v : ByteView) (m : Memory) (off : UInt64) (format : ByteLayout) : Option UInt64 :=
  if off.toNat+format.bytes ≤ v.length then
    some (FieldSlice.packLE (FieldSlice.regionOctets v m off.toNat format)).toUInt64
  else none

def putByte (v : ByteView) (m : Memory) (off : Nat) (value : UInt8) :=
  {m with regions := v.region.set m.regions (m.regions[v.region]!.set! (v.start+off) value)}

def writeByte (v : ByteView) (m : Memory) (off value : UInt64) : EffectResult :=
  if off.toNat < v.length ∧ value.toNat < 256 ∧ v.external then (some [],putByte v m off.toNat value.toUInt8)
  else (none,m)

def Access.apply (op : Access) (v : Borrow) (m : Memory) (args : Packet) : EffectResult :=
  match op,v,args with
  | .length,_,[] => (some [v.size.toUInt64],m)
  | .element,.words ws,[i] => (Packet.atom ws[i.toNat]?,m)
  | .element,.bytes b,[i] => (Packet.atom (readPacked b m i .u8),m)
  | .packed format,.bytes b,[i] => (Packet.atom (readPacked b m i format),m)
  | .store,.bytes b,[i,w] => writeByte b m i w
  | .within next,view,lo::hi::rest =>
    match view.between lo hi with
    | some b => next.apply b m rest
    | none => (none,m)
  | _,_,_ => (none,m)

theorem writeByte.refusal : (writeByte v m i w).1 = none ↔ v.length ≤ i.toNat ∨ 256 ≤ w.toNat ∨ ¬v.external := by
  unfold writeByte; cases ext : v.external <;> split <;> simp_all <;> omega

theorem writeByte.unchanged (h : (writeByte v m i w).1 = none) : writeByte v m i w = (none,m) := by
  unfold writeByte at *; split <;> simp_all

end Vive.Compiler.Correspondence.Lexical
