-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Scan.State
import ViveProofs.Renderer.Views.Counted.State

/-! Evaluate the projected scalar comparisons, octet loads and
    counter updates using the saved descriptors and scratch slots. -/
namespace ViveProofs.Renderer.Views.Scan
open Vive C.Views C.Views.Scan
open C.Views.Counted (operand constant bump)

variable {c : Cursor} {w : C.Views.Worker} {p : Path} {g : Registers} {real target : Slots} {m : Heap}
variable (h : At c w p g real target)

include h in
theorem At.test :
    (p.row c.job.plan .test).block.eval w.vars target m =
      some (.running ⟨if c.pos < c.job.stop then copy c.job.plan.body else c.job.plan.edges.equal,target,m⟩) := by
  obtain ⟨idx,_,_,_,_,eq,key⟩ := h.shape.vars
  have a := asWord (cell idx h.index)
  have b := asWord (cell key h.read.limit)
  have ok : C.Views.test (lookup w.vars target) c.job.plan.condition = some (decide (c.pos < c.job.stop)) := by
    rw [Plan.condition,eq]
    exact condition (a.lt b)
  simp [Path.row,Counted.Statement.block,Block.eval,ok]

include h in
private theorem loaded (addr : view? w.vars view = some j) (dst : word? w.vars d = some i)
    (v : readView target j = some desc) :
    (C.Views.Scan.load view c.job.plan.region.index d label_).block.eval w.vars target m =
      (desc.load? m c.pos).map (fun b => .running ⟨label_,Paint.slot target i b.toUInt64,m⟩) := by
  have size : i < target.size := Nat.lt_of_lt_of_le (word_bound dst) h.width
  have ix : value (lookup w.vars target) (operand c.job.plan.region.index) = some c.pos :=
    integer (cell h.shape.vars.1 h.index)
  cases read : desc.load? m c.pos <;>
    simp [C.Views.Scan.load,Counted.Statement.block,Block.eval,C.Views.access,enabled,getView,addr,v,ix,read,Paint.storeSlot dst size]

include h in
theorem At.first :
    (p.row c.job.plan .left).block.eval w.vars target m =
      (c.job.left.load? m c.pos).map (fun b => .running ⟨copy p.second,Paint.slot target g.a b.toUInt64,m⟩) :=
  loaded h h.shape.vars.2.2.2.1 h.shape.vars.2.1 h.read.left

include h in
theorem At.second :
    (p.row c.job.plan .right).block.eval w.vars target m =
      (c.job.right.load? m c.pos).map (fun b => .running ⟨copy p.check,Paint.slot target g.b b.toUInt64,m⟩) :=
  loaded h h.shape.vars.2.2.2.2.1 h.shape.vars.2.2.1 h.read.right

include h in
theorem At.same (values : temps g target (.check a b)) :
    (p.row c.job.plan .check).block.eval w.vars target m =
      some (.running ⟨if a = b then copy p.inc else p.mismatch c.job.plan,target,m⟩) := by
  have x := asWord (cell h.shape.vars.2.1 values.1)
  have y := asWord (cell h.shape.vars.2.2.1 values.2)
  have e := condition (x.equal y)
  simp [Path.row,Counted.Statement.block,Block.eval,operand,e,←UInt64.toNat_inj,UInt8.toNat_inj]

include h in
theorem At.ordered (values : temps g target (.check a b)) :
    (p.row c.job.plan .order).block.eval w.vars target m =
      some (.running ⟨if a < b then c.job.plan.edges.less else c.job.plan.edges.greater,target,m⟩) := by
  have x := asWord (cell h.shape.vars.2.1 values.1)
  have y := asWord (cell h.shape.vars.2.2.1 values.2)
  have cmp := condition (x.lt y)
  simp [Path.row,Counted.Statement.block,Block.eval,operand,cmp,UInt64.lt_iff_toNat_lt,UInt8.lt_iff_toNat_lt]

include h in
theorem At.bump :
    (p.row c.job.plan .inc).block.eval w.vars target m =
      some (.running ⟨copy p.latch,Paint.slot target g.index (c.pos+1),m⟩) := by
  have idx := h.shape.vars.1
  have pos := integer (CountedLoop.increased (cell idx h.index))
  have put := Paint.storeSlot (x:=c.pos+1) idx (Paint.bound h.index)
  simp [Path.row,Counted.Statement.block,Block.eval,pos,put]

end ViveProofs.Renderer.Views.Scan
