-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Scan.Shape
import ViveProofs.Renderer.Views.Scan.Shared

/-! Track an independent comparison cursor against its projected
    slots. A fitted position stays in range through the two reads,
    comparison and optional increment test. -/
namespace ViveProofs.Renderer.Views.Scan
open Vive C.Views C.Views.Scan
open C.Views.Counted (operand constant bump)

variable {w : C.Views.Worker}

def samples (r : Registers) (s : Slots) (inside : Prop) : Phase → Prop
  | .bind | .left | .advance | .increment => inside
  | .right a => inside ∧ readWord s r.a = some a.toUInt64
  | .check a b => inside ∧ readWord s r.a = some a.toUInt64 ∧ readWord s r.b = some b.toUInt64
  | .order a b => (inside ∧ readWord s r.a = some a.toUInt64 ∧ readWord s r.b = some b.toUInt64) ∧ a ≠ b
  | _ => True

def permitted (c : Cursor) := c.phase.point ∈ c.job.plan.points

structure Readings (g : Registers) (j : Job) (s : Slots) : Prop where
  left : readView s g.first = some j.left
  right : readView s g.second = some j.right
  limit : readWord s g.stop = some j.stop
  fits : j.stop ≤ j.left.len ∧ j.stop ≤ j.right.len

structure At (c : Cursor) (w : C.Views.Worker) (p : Path) (g : Registers) (real target : Slots) : Prop where
  shape : Shape w c.job.plan p g
  width : w.vars.length ≤ target.size
  shared : Shared w.params.length real target
  read : Readings g c.job target
  index : readWord target g.index = some c.pos
  temp : samples g target (c.pos < c.job.stop) c.phase
  point : permitted c

def label (path : Path) (c : Cursor) := path.label c.job.plan c.phase.point

theorem At.line (h : At c w path regs s t) :
    w.fetch (label path c) = some (path.row c.job.plan c.phase.point).block := h.shape.rows.2 _ h.point

inductive Partial (w : C.Views.Worker) : Option Cursor → Frame → Frame → Prop where
  | active (h : At c w p g real target) : Partial w (some c) ⟨loc,real,m⟩ ⟨label p c,target,m⟩
  | done (steps : Tail w to_) (same : Shared w.params.length real target) : Partial w none ⟨to_,real,m⟩ ⟨to_,target,m⟩

abbrev Tracked (w : C.Views.Worker) (ks : List Program.Saved) c real target :=
  Returning w.params.length ks ∧ Partial w c real target

theorem Readings.scratch (rd : Readings g j s) (safe : g.separate w) (temp : i ∈ g.scratch) :
    Readings g j (Paint.slot s i x) := by
  obtain ⟨_,a,b,d⟩ := safe.2.2.2 i temp
  constructor
  · simpa [readView,Paint.slot,a] using rd.left
  · simpa [readView,Paint.slot,b] using rd.right
  · simpa [readWord,Paint.slot,d] using rd.limit
  · exact rd.fits

variable {c : Cursor} {p : Path} {g : Registers} {real target : Slots}

theorem At.stage (h : At c w p g real target) (ready : samples g target (c.pos < c.job.stop) ph) (allowed : ph.point ∈ c.job.plan.points) :
    At {c with phase := ph} w p g real target :=
  ⟨h.shape,h.width,h.shared,h.read,h.index,ready,allowed⟩

theorem At.updated (h : At c w p g real target) (slot_ : i ∈ g.scratch)
    (index : readWord (Paint.slot target i x) g.index = some val)
    (temp : samples g (Paint.slot target i x) (val < c.job.stop) ph) (allowed : ph.point ∈ c.job.plan.points) :
    At ⟨c.job,val,ph⟩ w p g real (Paint.slot target i x) :=
  ⟨h.shape,by simp [Paint.slot,h.width],h.shared.skipped (h.shape.distinct.2.2.2 i slot_).1,
    h.read.scratch h.shape.distinct slot_,index,temp,allowed⟩

theorem At.left (h : At c w p g real target) (x : UInt8) (lt : c.pos < c.job.stop) :
    At {c with phase := .right x} w p g real (Paint.slot target g.a x.toUInt64) := by
  have ok : g.a < target.size := Nat.lt_of_lt_of_le (word_bound h.shape.vars.2.1) h.width
  exact h.updated (by simp [Registers.scratch])
    (by simpa [Paint.slot,readWord,h.shape.distinct.2.1] using h.index)
    ⟨lt,by simp [Paint.slot,readWord,ok]⟩ (by simp [Phase.point,Plan.points])

theorem At.right (h : At c w p g real target) (x : UInt8) (at_ : c.pos < c.job.stop ∧ readWord target g.a = some a.toUInt64) :
    At {c with phase := .check a x} w p g real (Paint.slot target g.b x.toUInt64) := by
  have ok : g.b < target.size := Nat.lt_of_lt_of_le (word_bound h.shape.vars.2.2.1) h.width
  apply h.updated (by simp [Registers.scratch]) (by simpa [Paint.slot,readWord,h.shape.distinct.2.2.1] using h.index)
  · exact ⟨at_.1,by simpa [Paint.slot,readWord,Ne.symm h.shape.distinct.1] using at_.2,by simp [Paint.slot,readWord,ok]⟩
  · simp [Phase.point,Plan.points]

theorem At.increment (h : At c w p g real target) :
    At {c with phase := .latch,pos := c.pos+1} w p g real (Paint.slot target g.index (c.pos+1)) := by
  exact h.updated (by simp [Registers.scratch]) (by simp [Paint.slot,readWord,Paint.bound h.index]) True.intro (by simp [Phase.point,Plan.points])

end ViveProofs.Renderer.Views.Scan
