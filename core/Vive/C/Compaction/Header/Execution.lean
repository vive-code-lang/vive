-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Header.Reader

/-! Interpret the runtime's size_t subtraction and multiplication.
The result pointer is an allocation identity and a byte offset. -/
namespace Vive.C.Compaction.Header

def Field.get (c : Cursor α) : Field → Nat
  | .len => c.storage.len
  | .cap => c.storage.cap
  | .kept => c.kept
  | .read => c.read

def Measure.eval (expr : Measure) (l : Layout) (c : Cursor α) :=
  l.sub (expr.upper.get c) (expr.lower.get c)

def Operand.get (l : Layout) (len start n : Nat) : Operand → Nat
  | .len => len
  | .start => start
  | .count => n
  | .stride => l.stride

structure Descriptor where
  pointer : Option (Nat × Nat)
  length : Nat
  deriving DecidableEq, Repr

def publish (l : Layout) (v : View α) : Descriptor :=
  ⟨v.first.map (fun addr => (addr.storage.base,addr.index*l.stride)),v.len⟩

def Slice.eval (body : Slice) (l : Layout) (base size first n : Nat) : Option Descriptor :=
  if first > size ∨ n > size-first then none else
  let get := Operand.get l size first n
  let addr := if get body.test = 0 then none else some (base,l.encode (l.encode (get body.offset)*get body.stride))
  some ⟨addr,l.encode (get body.count)⟩

def Library.eval (lib : Library) (l : Layout) (c : Cursor α) (first n : Nat) :=
  if first > lib.count.eval l c then none else
  let start := l.encode (lib.open_.skip.get c + l.encode first)
  lib.slice.eval l c.storage.base (lib.open_.size.get c) start n

variable {l : Layout} {c : Cursor α}

theorem Checked.measure (h : Checked header) (fit : l.Fits c.storage.cap)
    (valid : c.read ≤ c.storage.len) (limit : c.storage.len ≤ c.storage.cap) :
    (read header).map (fun lib => lib.count.eval l c) = some c.count := by
  rw [h.parsed]
  exact congrArg some (fit.diff limit valid)

theorem Checked.window (h : Checked header) (fit : l.Fits c.storage.cap)
    (valid : c.read ≤ c.storage.len) (limit : c.storage.len ≤ c.storage.cap) (first n : Nat) :
    (read header).bind (fun lib => lib.eval l c first n) = (c.view first n).map (publish l) := by
  rw [h.parsed]
  change Library.expected.eval l c first n = _
  simp only [Library.eval,Library.expected,Measure.eval,Field.get,fit.diff limit valid]
  unfold Cursor.view Cursor.count
  by_cases can : first ≤ c.storage.len-c.read
  · have inside : c.read+first ≤ c.storage.len := by omega
    have fits : l.encode first = first := fit.count (by omega)
    have fits' : l.encode (c.read+first) = c.read+first := fit.count (by omega)
    simp only [Nat.not_lt.mpr can,can,inside,↓reduceIte,fits,fits',Slice.eval,true_and,Nat.not_lt.mpr inside,false_or]
    by_cases size : n ≤ c.storage.len-(c.read+first)
    · have fitsLen : l.encode n = n := fit.count (by omega)
      simp only [size,Nat.not_lt.mpr size,↓reduceIte,Operand.get,fitsLen,fits',Option.map_some,publish]
      by_cases zero : n = 0
      · simp [zero,publish]
      · have valid := (fit.access (show c.read+first < c.storage.cap by omega)).offset
        simp [zero,valid,publish]
    · simp [size,show c.storage.len - (c.read + first) < n by omega]
  · simp [can,show c.storage.len-c.read < first by omega]

private def ptr (id : Nat) := if id = 0 then none else some id

def descriptor (b : Buffer α) : Resources.Storage := ⟨ptr b.base,b.cap,b.len,.buffer⟩

def allocation (id cap : Nat) : Resources.Allocation := ⟨ptr id,cap⟩

theorem Checked.free (h : Checked header) (b : Buffer α) :
    (Resources.Header.read header).bind (fun lib => lib.link (descriptor b)) =
      some (descriptor (Buffer.empty : Buffer α),allocation b.base b.cap) := by
  rw [h.storage.parsed]
  rfl

end Vive.C.Compaction.Header
