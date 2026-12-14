-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Representation
import Vive.C.Views.Scan.Cursor

/-! A bounded cursor run computes precisely the sign of the
    modeled library call. A mismatching pair exits immediately.
    Each matching pair takes six steps plus the optional
    index forwarding and increment check. -/
namespace ViveProofs.Renderer.Views.Scan
open Vive C.Views C.Views.Scan
open C.Views.Counted (operand constant bump)

variable {j : Job} {m : Heap} {i : UInt64} {n : Nat}

private theorem completed (k : Nat) (sign : Ordering) : Cursor.run m k (.done sign) = some (.done sign) := by
  cases k <;> rfl

private theorem splitRun (a b : Nat) (s : Step) :
    Cursor.run m (a+b) s = (Cursor.run m a s).bind (Cursor.run m b) := by
  induction a generalizing s with
  | zero => simp [Cursor.run]
  | succ n ih =>
    cases s
    case done => simp [completed]
    case more c =>
      simp only [Nat.succ_add,Cursor.run]
      cases c.next m <;> simp [ih]

private def next (j : Job) (i : UInt64) (pair : UInt8 × UInt8) :=
  if pair.1 = pair.2 then Step.more ⟨j,i+1,.test⟩ else Step.done (C.Views.Scan.order pair.1 pair.2)

def lap (j : Job) : Nat := 6 + j.plan.loadAfter.isSome.toNat + j.plan.incAfter.isSome.toNat

private theorem cycle (lt : i < j.stop) :
    Cursor.run m (lap j) (.more ⟨j,i,.test⟩) = (j.pair m i).map (next j i) := by
  cases lo : j.plan.loadAfter.isSome <;> cases hi : j.plan.incAfter.isSome <;>
  cases l : j.left.load? m i with
  | none => simp [Cursor.run,Cursor.next,Cursor.stage,lap,Plan.enter,Plan.step,lo,hi,Job.pair,lt,l]
  | some a =>
    cases r : j.right.load? m i with
    | none => simp [Cursor.run,Cursor.next,Cursor.stage,lap,Plan.enter,Plan.step,lo,hi,Job.pair,lt,l,r]
    | some b =>
      by_cases e : a = b
      · simp [Cursor.run,Cursor.next,Cursor.stage,lap,Plan.enter,Plan.step,lo,hi,Job.pair,lt,l,r,next,e]
      · by_cases shared : j.plan.edges.less = j.plan.edges.greater <;>
          simp [Cursor.run,Cursor.next,Cursor.stage,lap,Plan.enter,Plan.step,lo,hi,Job.pair,lt,l,r,next,e,shared]

theorem advanced (hit : i.toNat < (hi:UInt64).toNat) : (i+1).toNat = i.toNat+1 :=
  Arithmetic.increment_below (UInt64.lt_iff_toNat_lt.mpr hit)

theorem visits (eq : i.toNat + n = j.stop.toNat) :
    Cursor.run m (lap j*n+1) (.more ⟨j,i,.test⟩) = (j.prefix m i n).map Step.done := by
  induction n generalizing i with
  | zero =>
    have done : ¬i < j.stop := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp [Cursor.run,Cursor.next,done,Job.prefix]
  | succ n ih =>
    have lt : i < j.stop := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have later : (i+1).toNat+n = j.stop.toNat := by rw [advanced (UInt64.lt_iff_toNat_lt.mp lt)]; omega
    rw [show lap j*(n+1)+1 = lap j+(lap j*n+1) by rw [Nat.mul_succ];omega,splitRun,cycle lt,Job.prefix]
    cases j.pair m i with
    | none => rfl
    | some cell =>
      obtain ⟨a,b⟩ := cell
      by_cases same : a = b <;> simp [next,same,completed,ih later]

theorem result (order_ : j.first ≤ j.stop) :
    Cursor.run m (lap j*(j.stop.toNat-j.first.toNat)+1) (.more j.begin) = (j.memcmp m).map Step.done :=
  visits (by rw [UInt64.le_iff_toNat_le] at order_; omega)

end ViveProofs.Renderer.Views.Scan
