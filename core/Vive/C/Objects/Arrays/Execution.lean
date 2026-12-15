-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Arrays.Syntax
import Vive.C.Objects.Locals.Address

namespace Vive.C.Objects.Arrays
open Machine (Loan Slots Frame)
open Locals (Piece)

def null : Loan := ⟨0,0,.inline ByteArray.empty,0,0⟩

def Elements.fetch (e : Elements) (s : Slots) (outer : List Slots) : Option Loan := do
  match e.count with
  | some n =>
    let p ← e.source.locate s outer 0 (n*e.width)
    return {p with length := n}
  | none =>
    match ← s[e.source.slot]?.join with
    | .emptySlice => return null
    | .loan old =>
      let p ← old.current s outer
      guard (p.off+p.length*e.width ≤ p.captured.size)
      return p
    | _ => none

def narrow (p : Loan) (i n width : Nat) : Loan :=
  {p with off := p.off+i*width, length := n}

/-- The runtime stores a null pointer and length zero for an empty
    result, including a zero count at the end of the source. -/
def slice (p : Loan) (i n width : Nat) : Option Machine.Datum :=
  if i > p.length ∨ n > p.length-i then none
  else if n = 0 then some .emptySlice
  else some (.loan (narrow p i n width))

/-- The helper performs its test and the indexed byte displacement
    in the LP64 unsigned type used for counts and pointer offsets. -/
def issued (p : Loan) (i n : UInt64) (width : Nat) : Option Machine.Datum :=
  let size := p.length.toUInt64
  if i > size || n > size-i then none
  else if n.toNat = 0 then some .emptySlice
  else some (.loan {p with off := p.off+(i*width.toUInt64).toNat, length := n.toNat})

/-- Convert the machine-width calculation to the mathematical
    interval when the actual object fits the address type. -/
theorem issued_exact (len : p.length < 2^64) (fit : p.length*width < 2^64) :
    issued p i n width = slice p i.toNat n.toNat width := by
  have size : p.length.toUInt64.toNat = p.length := Nat.mod_eq_of_lt len
  by_cases large : p.length < i.toNat
  · simp [issued,slice,UInt64.lt_iff_toNat_lt,size,large]
  have small : i ≤ p.length.toUInt64 := UInt64.le_iff_toNat_le.mpr (by omega)
  have off : (i*width.toUInt64).toNat = i.toNat*width := by
    have hi := Nat.mul_le_mul_right width (Nat.le_of_not_gt large)
    rw [UInt64.toNat_mul,show width.toUInt64.toNat = width % 2^64 from rfl,Nat.mul_mod_mod,Nat.mod_eq_of_lt (by omega)]
  simp [issued,slice,UInt64.lt_iff_toNat_lt,UInt64.toNat_sub_of_le _ _ small,size,large,narrow,off]

def item (p : Loan) (i width : Nat) := narrow p i 1 width

def piece (e : Elements) (pos val : Nat) : Piece :=
  ⟨val,pos,e.width,Storage.named e.element⟩

def exchange (e : Elements) (p : Loan) (s : Slots) (val : Nat) : Option Slots := do
  let old := Locals.copy (Storage.named e.element) p e.width
  let bytes ← (piece e p.off val).install s p.captured
  return (s.set! e.source.slot (some (.inline bytes))).set! val (some old)

/-- An incoming slice points into host memory rather than an inline frame.
    Its children retain the same allocation. -/
def Elements.descriptor (e : Elements) (s : Slots) : Option View := do
  guard e.count.isNone
  let .descriptor v ← s[e.source.slot]?.join | none
  return v

/-- The runtime uses a null pointer for an empty child, even at the end of the parent. -/
def windowValue (v : View) : Machine.Datum := if v.length = 0 then .emptySlice else .descriptor v

def short (l : Core.ByteLayout) (len i : UInt64) : Bool :=
  if l = .u8 then decide (i ≥ len) else len < l.bytes.toUInt64 || i > len - l.bytes.toUInt64

def readOctets (host : ByteIO.Host) (l : Core.ByteLayout) (p : Loan) (i : Nat) :=
  (ByteIO.layout l).read host (fun k => p.captured[p.off+i+k]!)

def Action.eval (vars : Machine.Vars) (s : Slots) (outer : List Slots) (base : Machine.Bases) (m : Memory) : Action → Option Frame
  | .whole dst e y => do
    let p ← e.fetch s outer
    Locals.write s m dst (.loan p) y
  | .window dst e start count y n => do
    let env := Machine.env vars s base
    let i ← env.word start
    let len ← env.word count
    let request : Option (Option Machine.Datum) := match e.fetch s outer with
      | some p => some (issued p i len e.width)
      | none => do
        let v ← e.descriptor s
        pure ((v.opening (base v.region) i len e.width 1 .same).map windowValue)
    match ← request with
    | none => return ⟨n,s,m⟩
    | some q => Locals.write s m dst q y
  | .item dst e idx y n => do
    let i ← (Machine.env vars s base).word idx
    let request : Option (Option Machine.Datum) := match e.fetch s outer with
      | some p => some (if i.toNat < p.length then some (.loan (Arrays.item p i.toNat e.width)) else none)
      | none => do
        let v ← e.descriptor s
        pure (if i < v.length then some (Machine.Datum.descriptor ⟨v.region,v.position i e.width,1⟩) else none)
    match ← request with
    | none => n.map fun pc => ⟨pc,s,m⟩
    | some q => Locals.write s m dst q y
  | .octets dst e idx l y n => do
    let i ← (Machine.env vars s base).word idx
    let p ← e.fetch s outer
    if short l p.length.toUInt64 i then return ⟨n,s,m⟩
    let value := readOctets Views.Packed.portable l p i.toNat
    return ⟨y,← Machine.put vars s dst value.toNat,m⟩
  | .exchange e idx val y n => do
    let p ← e.fetch s outer
    let i ← (Machine.env vars s base).word idx
    if i.toNat < p.length then
      return ⟨y,← Arrays.exchange e (Arrays.item p i.toNat e.width) s val,m⟩
    else return ⟨n,s,m⟩

theorem Action.heap {b : Action} (h : b.eval vars s outer base m = some f) : f.heap = m := by
  cases b <;> obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp h
  case whole => exact Locals.write_kept tail
  all_goals obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp tail
  case window =>
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp tail
    split at tail
    · cases tail; rfl
    · exact Locals.write_kept tail
  case item =>
    split at tail
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp tail; rfl
    · exact Locals.write_kept tail
  case octets =>
    dsimp only at tail
    split at tail
    · cases tail; rfl
    · simp only [pure_bind] at tail
      obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp tail
      cases done; rfl
  case exchange =>
    split at tail
    · obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp tail; cases done; rfl
    · cases tail; rfl

theorem window_incoming (kind : e.count = none) (source : s[e.source.slot]? = some (some (.descriptor v)))
    (idx : (Machine.env vars s base).word x = some i) (len : (Machine.env vars s base).word a = some count) :
    (Action.window dst e x a y n).eval vars s outer base m =
      match v.opening (base v.region) i count e.width 1 .same with
      | none => some ⟨n,s,m⟩
      | some q => Locals.write s m dst (windowValue q) y := by
  cases h : v.opening (base v.region) i count e.width 1 .same <;>
    simp [Action.eval,Elements.fetch,Elements.descriptor,kind,source,idx,len,guard,h]

theorem item_incoming (kind : e.count = none) (source : s[e.source.slot]? = some (some (.descriptor v)))
    (idx : (Machine.env vars s base).word x = some i) :
    (Action.item dst e x y n).eval vars s outer base m =
      if i < v.length then Locals.write s m dst (.descriptor ⟨v.region,v.position i e.width,1⟩) y
      else n.map fun pc => ⟨pc,s,m⟩ := by
  by_cases hit : i < v.length <;>
    simp [Action.eval,Elements.fetch,Elements.descriptor,kind,source,idx,guard,hit]

end Vive.C.Objects.Arrays
