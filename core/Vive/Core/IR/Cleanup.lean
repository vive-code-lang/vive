-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Occupancy

/-! Ordered lists of owning slots before each instruction. The compiler
    computes a compact frame and serialization exposes the explicit rows. -/
namespace Vive.Core.Cleanup

/-- The declaration fixes destructor order once. Each instruction supplies
    the state of the owning homes in that order, including open partitions. -/
inductive Storage where
  | masks (order : List Nat) (rows : Array Occupancy)
  | explicit (rows : Array (List Nat))

def Storage.at? : Storage → Nat → Option (List Nat)
  | .explicit rows,pc => rows[pc]?
  | .masks order rows,pc => rows[pc]?.map fun bits => order.filter bits.contains

def Storage.rows : Storage → Array (List Nat)
  | .explicit rows => rows
  | .masks order bits => bits.map fun row => order.filter row.contains

private theorem Storage.row (s : Storage) (pc : Nat) : s.rows[pc]? = s.at? pc := by
  cases s <;> simp [Storage.rows,Storage.at?]

private theorem Storage.reads {a b : Storage} (same : a.rows = b.rows) (pc : Nat) : a.at? pc = b.at? pc := by
  rw [←Storage.row,←Storage.row,same]

end Vive.Core.Cleanup

namespace Vive.Core

def Cleanup := Quot (fun x y : Cleanup.Storage => x.rows = y.rows)

namespace Cleanup

@[inline] def masks (order : List Nat) (rows : Array Occupancy) : Cleanup := Quot.mk _ (.masks order rows)
@[inline] def explicit (rows : Array (List Nat)) : Cleanup := Quot.mk _ (.explicit rows)

instance : Inhabited Cleanup := ⟨masks [] #[]⟩

@[inline] def rows (c : Cleanup) : Array (List Nat) := Quot.lift Storage.rows (fun _ _ eq => eq) c

@[inline] def at? (c : Cleanup) (pc : Nat) : Option (List Nat) :=
  Quot.lift (fun s : Storage => s.at? pc) (fun _ _ eq => Storage.reads eq pc) c

instance : Repr Cleanup := ⟨fun c n => reprPrec c.rows n⟩

@[simp] theorem rows_explicit (xs : Array (List Nat)) : (explicit xs).rows = xs := rfl

@[simp] theorem at?_explicit (xs : Array (List Nat)) (pc : Nat) : (explicit xs).at? pc = xs[pc]? := rfl

@[simp] theorem at?_masks (order xs pc) :
    (masks order xs).at? pc = xs[pc]?.map (fun row => order.filter row.contains) := rfl

theorem rows_at (c : Cleanup) (pc : Nat) : c.rows[pc]? = c.at? pc := Quot.inductionOn c (fun t => t.row pc)

theorem eq_of_rows {x y : Cleanup} (same : x.rows = y.rows) : x = y := by
  induction x using Quot.inductionOn
  induction y using Quot.inductionOn
  exact Quot.sound same

@[simp] theorem explicit_rows (s : Cleanup) : explicit s.rows = s := eq_of_rows rfl

end Cleanup
end Vive.Core
