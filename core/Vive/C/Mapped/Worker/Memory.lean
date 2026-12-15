-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Inputs
import Vive.C.Mapped.Owners.Model

/-! The read-only memory lent by an application to a mapped worker.
Objects have the C type, element stride and initialized members supplied
by the application's layout. A slice carries an element count, while
a text descriptor carries a byte count. -/
namespace Vive.C.Mapped.Body

structure Span where
  base : UInt64
  count : UInt64
  deriving Repr, DecidableEq, Inhabited

def Span.valid (v : Span) (stride : UInt64) :=
  0 < stride.toNat ∧ (0 < v.count.toNat → 0 < v.base.toNat) ∧
  v.base.toNat + v.count.toNat * stride.toNat ≤ 2^64

def Span.offset (v : Span) (stride i : UInt64) := v.base + i*stride

theorem Span.element {v : Span} {stride : UInt64} (ok : v.valid stride) (i : UInt64) (bound : i.toNat < v.count.toNat) :
    (v.offset stride i).toNat = v.base.toNat + i.toNat * stride.toNat ∧
    0 < (v.offset stride i).toNat ∧ (v.offset stride i).toNat + stride.toNat ≤ 2^64 := by
  obtain ⟨pos,real,total⟩ := ok
  have start := real (by omega)
  have fits := Nat.mul_le_mul_right stride.toNat (Nat.succ_le_of_lt bound)
  rw [Nat.succ_mul] at fits
  simp only [offset, UInt64.toNat_add, UInt64.toNat_mul]
  omega

inductive Cell where
  | integer (v : Int)
  | pointer (p : UInt64)
  | object (p : UInt64)
  | array (p size stride : UInt64)
  | descriptor (v : Span)
  deriving Repr, DecidableEq

def Cell.data : Cell → Option UInt64
  | .pointer p | .array p .. => some p
  | _ => none

structure Space where
  width : String → UInt64
  member : UInt64 → Path → Option Cell
  byte : UInt64 → Option UInt8

/-- Bytes actually consulted by a non-empty memcmp. Empty spans
read no storage, including when their data pointer is null. -/
def Space.read (m : Space) (v : Span) : Option (Array UInt8) :=
  ((List.range v.count.toNat).mapM (fun i => m.byte (v.base + i.toUInt64))).map List.toArray

def Space.equal (m : Space) (x y : Span) : Option Bool := do
  if x.count != y.count then return false
  if x.count == 0 then return true
  return (← m.read x) == (← m.read y)

private theorem mapped_length {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp h
    obtain ⟨bs,hit,eq⟩ := Option.bind_eq_some.mp rest
    cases eq
    simp [ih hit]

theorem Space.length {m : Space} (h : m.read v = some bytes) : bytes.size = v.count.toNat := by
  obtain ⟨xs,hit,rfl⟩ := Option.map_eq_some'.mp h
  simpa using mapped_length hit

theorem Space.compared {m : Space} (left : m.read x = some xs) (right : m.read y = some ys) :
    m.equal x y = some (xs == ys) := by
  have a := Space.length left
  have b := Space.length right
  by_cases eq : x.count = y.count
  · by_cases zero : y.count = 0
    · have empty : xs = #[] := Array.size_eq_zero_iff.mp (by simpa [eq,zero] using a)
      have also : ys = #[] := Array.size_eq_zero_iff.mp (by simpa [zero] using b)
      simp [equal,eq,zero,empty,also]
    · simp [equal,eq,zero,left,right]
  · have ne : xs ≠ ys := fun same => eq (UInt64.toNat_inj.mp (by rw [← a,← b,same]))
    simp [equal,eq,ne]

/-- Payload widths in declaration order. Empty alternatives have no C members. -/
inductive RecordShape (α : Type) where
  | fields (types : List α)
  | arms (widths : List Nat) (types : List α)
  deriving Repr, DecidableEq

def RecordShape.members : RecordShape α → List α
  | .fields xs | .arms _ xs => xs

def RecordShape.widths : RecordShape α → Option (List Nat)
  | .fields _ => none
  | .arms ns _ => some ns

inductive Datum where
  | tagged (tag first : Nat) (payload : List Datum)
  | product (values : List Datum)
  | word (n : UInt64)
  | flag (value : Bool)
  | object (p : UInt64)
  | text (v : Span)
  | sequence (v : Span)
  | vector (v : Vectors.Dense)
  | owner (buffer : Owners.Buffer)
  deriving Repr, Inhabited

namespace Datum
mutual
  def equal : Datum → Datum → Bool
    | .tagged a k xs, .tagged b l ys => a == b && k == l && members xs ys
    | .product xs,.product ys => members xs ys
    | .word a,.word b => a == b
    | .flag a,.flag b => a == b
    | .object a,.object b => a == b
    | .text a,.text b | .sequence a,.sequence b => decide (a = b)
    | .vector a,.vector b => decide (a = b)
    | .owner a,.owner b => decide (a = b)
    | _,_ => false
  def members : List Datum → List Datum → Bool
    | [],[] => true
    | x::xs,y::ys => equal x y && members xs ys
    | _,_ => false
end

private theorem same (a b : Datum) : equal a b ↔ a = b := by
  induction a using Datum.rec (motive_2 := fun xs => ∀ ys, members xs ys = true ↔ xs = ys) generalizing b
  case nil ys => cases ys <;> dsimp only [members] <;> simp
  case cons _ _ _ _ ys => cases ys <;> dsimp only [members] <;> simp_all
  all_goals cases b <;> dsimp only [equal] <;> simp_all [and_assoc]

instance : DecidableEq Datum := fun a b => decidable_of_iff (equal a b) (same a b)
end Datum

def datum : Argument → Datum
  | .word n => .word n
  | .flag b => .flag b
  | .object _ p => .object p
  | .sequence _ p n => .sequence ⟨p,n⟩
  | .bytes _ p n => .text ⟨p,n⟩

def Datum.length : Datum → Option UInt64
  | .vector b => some b.storage.len.toUInt64
  | .owner b => some b.data.size.toUInt64
  | .text v | .sequence v => some v.count
  | _ => none

inductive Element where
  | record (ctype : String)
  | text
  deriving Repr, DecidableEq

def Element.ctype : Element → String
  | .record n => n
  | .text => "vv_bytes"

/-- The expression either takes the address of a record element or
loads the text descriptor at that address. -/
def Element.at (m : Space) (e : Element) (p : UInt64) : Option Datum :=
  match e with
  | .record _ => some (.object p)
  | .text => do
    let .descriptor v ← m.member p [] | none
    return .text v

def Element.load (m : Space) (e : Element) (v : Span) (i : UInt64) :=
  e.at m (v.offset (m.width e.ctype) i)

end Vive.C.Mapped.Body
