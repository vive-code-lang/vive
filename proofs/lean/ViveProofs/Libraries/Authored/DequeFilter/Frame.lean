-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeFilter.Finish
import ViveProofs.Libraries.Authored.DequeFilter.Plan

namespace ViveProofs.Libraries.Authored.DequeFilter
open Vive.Core Reference Library Collection

def token (table : Value) (head read write left : Nat) :=
  Value.record [table,Ring.val head,Ring.val read,Ring.val write,Ring.val left]
def Scan.table (s : Scan) := s.result.storage
def Scan.role (s : Scan) := token s.table s.ring.head s.src s.dst s.left
def Scan.visit (s : Scan) := Value.record [s.role]
def start (r : Ring.Request) := r.call [r.ring.value,none] (some [none,(Scan.initial r).role])
structure Cursor extends Scan where
  sound : toScan.Valid
structure Pending extends Cursor where
  vacant : toScan.gap
  value : Value

namespace Cursor
variable (c : Cursor)
local notation "s" => c.toScan
def probe := c.toRequest.call [Value.reference (s).role,none] (if (s).active then
  some [Value.reference (s).role,Value.reference (s).item] else none)
def keep := c.toRequest.call [(s).role] (if (s).active then some [(s).keep.role] else none)
def next := c.toRequest.call [(s).role,none,none] (if (s).active then some [none,(s).take.visit,(s).item] else none)
def moves := if (s).gap then (s).left else 0
def close := { c.toRequest.call [(s).role,none] (some [none,(s).finish.value]) with units:=c.moves }
def env (x : Value) : Input := { Ring.env c.toRequest c.cells 0 0 0 x with
  scalar
    | "read" => (s).src.toUInt64
    | "write" => (s).dst.toUInt64
    | "left" => (s).left.toUInt64
    | _ => c.ring.head.toUInt64 }
def input := c.env (.word 0)
end Cursor
def Pending.input (c : Pending) := c.toCursor.env c.value
def Pending.put (c : Pending) :=
  c.toRequest.call [c.toScan.visit,c.value,none] (some [none,none,(c.toScan.put c.value).role])
def Pending.leave (c : Pending) := c.toRequest.call [c.toScan.visit,none] (some [none,c.toScan.role])

theorem role (e : Input) (v i j n) : value e (Plan.role v i j n) =
    token (value e v) (index e Ring.Plan.head) (index e i) (index e j) (index e n) := by
  simp [token,Plan.role,index,Ring.val]
namespace Cursor
variable (c : Cursor) (x : Value)
local notation "e" => c.env x
local notation "s" => c.toScan
@[simp] theorem head : index e Ring.Plan.head=c.ring.head := UInt64.toNat_ofNat_of_lt' c.valid.fits.2.1
@[simp] theorem cap : index e Ring.Plan.cap=c.ring.cap := by
  change c.cells.size.toUInt64.toNat=_
  rw [c.sound.capacity]; exact UInt64.toNat_ofNat_of_lt' c.valid.fits.1
@[simp] theorem read_ : index e Plan.src=(s).src := UInt64.toNat_ofNat_of_lt' (Scan.bounded _ c.sound.bound)
@[simp] theorem write_ : index e Plan.dst=(s).dst :=
  UInt64.toNat_ofNat_of_lt' (Scan.bounded _ (Nat.le_trans c.sound.order c.sound.bound))
@[simp] theorem left_ : index e Plan.left=(s).left :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) c.valid.fits.2.2)
@[simp] theorem table : value e Ring.Plan.row=(s).table := by
  change Value.indexed (Store.count c.cells) c.cells=_
  rw [c.sound.count]; rfl
@[simp] theorem old : value e Plan.scan=(s).role := by simp [Plan.scan,role,Scan.role]
@[simp] theorem held : value e Plan.visit=(s).visit := by simp [Plan.visit,Scan.visit]
theorem ready : (s).left=0 ↔ ¬(s).active := by unfold Scan.left Scan.active; omega
theorem zero : Question.test c.input (.cmp .eq Plan.left 0) ↔ ¬(s).active := by
  simp [input,Laws.eq,c.ready]
theorem remaining (a : (s).active) : index e (Plan.left-1) = (s).take.left := by
  have low : 1≤(s).left := by unfold Scan.active at a; unfold Scan.left; omega
  rw [Laws.sub _ (by rw [left_]; exact low),left_]
  change c.ring.len-c.seen-1=c.ring.len-(c.seen+1); omega
theorem advance (i k) (at_ : index e i = c.ring.bucket k) (a : k < c.ring.len) :
    index e (Plan.after e i) = c.ring.bucket (k+1) := by
  have width := c.valid.fits.1
  have pos := c.valid.inside a
  have sum : index e (i+1) = c.ring.bucket k+1 := by
    rw [Laws.add _ (by rw [at_]; change c.ring.bucket k+1<2^64; omega),at_]; rfl
  rw [←Scan.follows c.toRequest a,Plan.after,cap,sum]
  unfold Cycle.next; split <;> simp [Laws.atZero,sum]
end Cursor
end ViveProofs.Libraries.Authored.DequeFilter
