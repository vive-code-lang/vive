-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Code
import ViveProofs.Libraries.BTree.Insert.Ascend

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {w : Indices} {x : Entry.Needle v} {r : Row}

def Loop (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Entry.Needle v) (root h : Nat) :=
  ∀ (w : Indices) (r : Row) (a : Nat) (s : Supply) (outside : List Nat) (lo pos : Nat),
    Block w a h r → Pool w (outside++(r.part a).pages) s → 20*(v.cells.size/4+3) ≤ w.size →
    Allowance w outside (r.part a) v.cells.size → r.count < 9 →
    Binds v.toStore lo r.slots → Entry.Window x lo (lo+r.slots.length) →
    Runs p pol q m 25 (focus x root w s a pos) (post x root w outside (r.part a) (h+1) lo m)

def chosen (x : Entry.Needle v) (root : Nat) (w : Indices) (s : Supply) (a i kid : Nat) (b : Bank) :=
  (focus x root w s a i b).set 28 (reg kid)

theorem step (g : Layout p q v.projection) (next : Loop p pol q m x root h)
    (b : Block w a (h+1) r) (pool : Pool w (outside++(r.part a).pages) s) (size : 20*(v.cells.size/4+3) ≤ w.size)
    (stock : Allowance w outside (r.part a) v.cells.size) (order : Binds v.toStore lo r.slots)
    (low : i ≤ r.count) (small : w.map (r.child i).addr < 9) (range : Entry.Window x (lo+r.start i) (lo+r.stop i)) :
    Runs p pol q m 62 (chosen x root w s a pos (r.child i).addr) (post x root w outside (r.part a) (h+2) lo m) := by
  let child := r.child i
  obtain ⟨c,shape,at_⟩ := Window.select r low
  change r=c.wrap (.one child) at shape
  have start : r.start i=c.left.prev.length := by rw [shape,←at_];exact (Prepare.single c child).2.1
  obtain ⟨t,eq,hdr⟩ := (b.kids i low).1.unpack
  change child=t.part child.addr at eq
  have slots : t.slots=child.slots := congrArg Part.slots eq.symm
  have sub : Entry.Window x (lo+r.start i) (lo+r.start i+t.slots.length) := by
    rw [slots,Nat.add_assoc];exact range
  have used := (shape ▸ pool).reorder (reorder outside a c child)
  have allowance := Allowance.descend (shape ▸ b) (shape ▸ stock)
  have more := next w t child.addr s _ _ pos hdr (eq ▸ used) size (eq ▸ allowance)
    (hdr.hdr.count ▸ small) (slots ▸ order.child low) sub
  rw [←eq,start] at more
  intro frame
  refine At.write (g.body.site 62) 20 child.addr.toUInt64 rfl ?_
  refine At.jump (g.body.site 63) ?_
  refine (At.rebase more rfl).weaken ?_
  intro _ _ _ hit
  rw [shape]
  exact ascend (shape ▸ b) hit

end ViveProofs.Libraries.BTree.Insert
