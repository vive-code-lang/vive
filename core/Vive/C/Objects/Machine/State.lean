-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Inference
import Vive.C.Objects.Naturality

namespace Vive.C.Objects.Machine
open Scalar (CType Expr Number Place)
abbrev Vars := List Variable
abbrev Bases := Nat → UInt64

inductive Backing where
  | inline (bytes : ByteArray)
  | scalar (width : Nat) (bits : UInt64)

/-- A scalar occupies its low bytes in little-endian order. Keep the
    whole carrier so the owner proof also identifies the exact slot value. -/
def Backing.bytes : Backing → ByteArray
  | .inline a => a
  | .scalar n w => ⟨Array.ofFn fun i : Fin n => (w >>> (8 * i.val).toUInt64).toUInt8⟩

/-- A reference into a frame object or scalar. The activation depth, slot
    and byte offset determine a dereference. The captured bytes record its
    initial referent for the lifetime proof. -/
structure Loan where
  slot : Nat
  off : Nat
  backing : Backing
  depth : Nat
  length : Nat := 1

abbrev Loan.captured (p : Loan) := p.backing.bytes

@[simp] theorem Loan.captured_inline : (Loan.mk i pos (.inline data) d n).captured = data := rfl

/-- Scalars carry their complete low representation in a machine
    word. Loads interpret it at the physical C declaration's type. -/
inductive Datum where
  | number (bits : UInt64)
  | descriptor (v : View)
  | inline (bytes : ByteArray)
  | emptySlice
  | loan (p : Loan)
  | array (items : List Datum)

def Backing.datum : Backing → Datum
  | .inline a => .inline a
  | .scalar _ w => .number w

def Backing.get? (width : Nat) : Datum → Option Backing
  | .inline a => some (.inline a)
  | .number w => some (.scalar width w)
  | _ => none

@[simp] theorem Backing.restore (p : Backing) : get? p.bytes.size p.datum = some p := by
  cases p <;> simp [datum,get?,bytes,ByteArray.size]

abbrev Slots := Array (Option Datum)

/-- Going into a callee or returning to its parent shifts the depth
    of a local pointer. The owner slot, offset and value stay put. -/
def rebase (depth : Nat → Nat) : Datum → Datum
  | .loan p => .loan {p with depth := depth p.depth}
  | x => x

abbrev lift := rebase (·+1)
abbrev lower := rebase (·-1)

def inherit (args : Slots) := args.map (Option.map lift)

def slot (s : Slots) (outer : List Slots) (d i : Nat) := ((s::outer)[d]?).bind (·[i]?.join)

def Loan.current (p : Loan) (s : Slots) (outer : List Slots) : Option Loan := do
  let value ← Machine.slot s outer p.depth p.slot
  let backing ← Backing.get? p.captured.size value
  return {p with backing}

theorem Loan.current_eq {p : Loan} (h : Machine.slot s outer p.depth p.slot = some p.backing.datum) :
    p.current s outer = some p := by
  simp [current,h,Loan.captured]

def index (vars : Vars) (p : Place) := p.index? vars Variable.name Variable.pointer
def get (vars : Vars) (s : Slots) (p : Place) := (index vars p).bind (fun i => s[i]?.join)

def kind (vars : Vars) (p : Place) := (index vars p).bind (fun i => (vars[i]?).map Variable.ty)
def ctype : Storage → CType
  | .flag => .boolean
  | .integer r => .fixed r

def numeric (vars : Vars) (p : Place) := ((kind vars p).bind Storage.named).map ctype

/-- A slice parameter denotes an interval in the caller's allocation
    table. The null descriptor produced by an empty subrange also
    supplies length zero to a subsequent indexed access. -/
def view (s : Slots) (i : Nat) : Option View := do
  match ← s[i]?.join with
  | .descriptor v => return v
  | .emptySlice => return ⟨0,0,0⟩
  | _ => none

def descriptor (vars : Vars) (s : Slots) (p : Place) : Option View := do
  let .descriptor v ← get vars s p | none
  return v

def aggregate (vars : Vars) (s : Slots) (p : Place) : Option ByteArray := do
  let .inline bytes ← get vars s p | none
  return bytes

def contents (ty : CType) : Datum → Option Int
  | .number bits => some (ty.convert bits.toNat)
  | _ => none

def scalar (vars : Vars) (s : Slots) (p : Place) : Option Scalar.Cell := do
  let ty ← numeric vars p
  return ⟨ty,(get vars s p).bind (contents ty),true⟩

def lookup (vars : Vars) (s : Slots) : Scalar.Lookup
  | .outer (.field p "len") => ((index vars p).bind (view s)).map fun v => ⟨.u64,some v.length.toNat,false⟩
  | .outer p => scalar vars s p
  | .temp _ => none

def env (vars : Vars) (s : Slots) (bases : Bases) : Inputs Datum :=
  ⟨lookup vars s, descriptor vars s, aggregate vars s, get vars s, bases, fun _ => 0⟩

def set (vars : Vars) (s : Slots) (p : Place) (x : Datum) : Option Slots := do
  let k ← index vars p
  guard (k < s.size)
  return s.set! k (some x)

def converted (ty : CType) (v : Int) := Datum.number (Core.intWord (ty.convert v))

def put (vars : Vars) (s : Slots) (p : Place) (v : Int) : Option Slots := do
  set vars s p (converted (← numeric vars p) v)

def decode (vars : Vars) (p : Place) (bytes : ByteArray) : Datum :=
  match numeric vars p with
  | none => .inline bytes
  | some ty => converted ty (load bytes 0 bytes.size).toNat

def published (vars : Vars) (p : Place) : Assignment Datum → Datum
  | .array xs => .array xs
  | .descriptor d => .descriptor d
  | .inline bytes => decode vars p bytes

def install (vars : Vars) (s : Slots) : Option (Place × Assignment Datum) → Option Slots
  | none => some s
  | some (p,x) => set vars s p (published vars p x)

structure Frame where
  label : String
  slots : Slots
  heap : Memory

inductive Status where
  | running (f : Frame)
  | returned (ok : Bool) (slots : Slots) (heap : Memory)
  | fault (slots : Slots) (heap : Memory)
  | undefined

def publish (vars : Vars) (s : Slots) (out : Exit Datum) : Option Frame := do
  return ⟨out.target,← install vars s out.publish,out.regions⟩

def object (vars : Vars) (s : Slots) (bases : Bases) (m : Memory) (cmd : Command) :=
  (cmd.exec (env vars s bases) m).bind (publish vars s)

end Vive.C.Objects.Machine
