-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Paint.Cursor
import ViveProofs.Renderer.Views.Paint.Bulk

/-! A complete cursor run agrees with one call to memset followed
    by the index update. Its fuel counts the test, store, advance
    and backedge per byte, then the last test. -/
namespace ViveProofs.Renderer.Views.Paint
open Vive C.Views C.Views.Paint
open C.Views.Counted (operand constant bump)

variable {j : Job} {m : Heap} {n : Nat} {vars : Vars} {s : Slots}

def before (j : Job) (k : Nat) : Cursor := ⟨j,position j k,.test⟩

private theorem delayed (first next : Nat) (st : Step) :
    Cursor.run vars s (first+next) st = (Cursor.run vars s first st).bind (Cursor.run vars s next) := by
  induction first generalizing st with
  | zero => simp [Cursor.run]
  | succ n ih =>
    cases st
    case done => cases next <;> simp [Cursor.run,Nat.succ_add]
    case more c h =>
      simp only [Nat.succ_add,Cursor.run]
      cases Cursor.next c vars s h <;> simp [ih]

theorem roomNext (space : Room j) (lt : n < j.count.toNat) :
    position j n ≠ j.stop ∧ position j n + 1 = position j (n+1) := by
  have here := space.position (Nat.le_of_lt lt)
  have last := space.position (Nat.le_refl _)
  have next := space.position lt
  rw [stop_] at last
  have hi := j.stop.toNat_lt
  constructor
  · intro eq; rw [eq] at here; omega
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add,here,next,show (1:UInt64).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
    omega

private theorem cycle (space : Room j) (lt : n < j.count.toNat) :
    Cursor.run vars s 4 (.more (before j n) m) =
      (j.write m (position j n)).map (.more (before j (n+1))) := by
  obtain ⟨ne,eq⟩ := roomNext space lt
  cases h : j.write m (position j n) <;> simp [Cursor.run,Cursor.next,before,ne,eq,h]

theorem visits (space : Room j) (le : n ≤ j.count.toNat) :
    Cursor.run vars s (4*n) (.more j.begin m) = (j.prefix m n).map (.more (before j n)) := by
  induction n with
  | zero => simp [Cursor.run,Job.prefix,Job.begin,before,position]
  | succ n ih =>
    rw [Nat.mul_succ,delayed,ih (by omega),Job.prefix]
    cases j.prefix m n
    · rfl
    · exact cycle space le

theorem complete (space : Room j) :
    Cursor.run vars s (4*j.count.toNat+1) (.more j.begin m) =
      (j.memset m).bind (fun heap => (j.publish vars s).map (fun slots => .done j.plan.exit slots heap)) := by
  rw [delayed,visits space (Nat.le_refl _),Job.memset]
  cases h : j.prefix m j.count.toNat
  · rfl
  · cases e : j.publish vars s <;> simp [Cursor.run,Cursor.next,before,stop_,e]

end ViveProofs.Renderer.Views.Paint
