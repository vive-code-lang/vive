-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Allocation

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Start

def code (nodes path spine take : String) : List Instr :=
  [.step (.call nodes [] [0, 4, 5] []) 1 1,
   .step (.call path [] [4, 5, 6] []) 2 10,
   .step (.set 7 (.lit 0)) 3 3,
   .step (.call spine [] [4, 6, 7, 5, 1] []) 4 9,
   .step (.pack 2 [6, 7]) 5 5,
   .step (.set 3 (.lit 0)) 6 6,
   .step (.call take [] [4, 2, 1, 3] []) 7 7,
   .step (.drop 4) 8 8,
   .ret true,
   .step (.drop 6) 10 10,
   .step (.drop 4) 11 11,
   .ret false]

structure Allocator (p : Checked) where
  nodes : Target p
  path : Target p
  fields : Body nodes.proc Nodes.code 0
  allocate : Body path.proc Path.code 4

def allocator? (p : Checked) (q : CheckedProc) : Option (Allocator p) := do
  let n ← target p q 0
  let t ← target p q 1
  return ⟨n,t,(← body? n.proc Nodes.code 0).down,(← body? t.proc Path.code 4).down⟩

structure Layout (p : Checked) (q : CheckedProc) where
  alloc : Allocator p
  spine : Target p
  take : Target p
  body : Body q (code alloc.nodes.name alloc.path.name spine.name take.name) 4
  descend : Spine.Layout p spine.proc
  pop : Side.Layout p take.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let alloc ← allocator? p q
  let s ← target p q 3
  let t ← target p q 6
  return ⟨alloc,s,t,(← body? q (code alloc.nodes.name alloc.path.name s.name t.name) 4).down,← Spine.inspect p s.proc,
    ← Side.inspect p t.proc⟩

abbrev position (v : Arena) (r : UInt64) := first r 0 v.n

def args (v : Arena) (r : UInt64) (out : Option Tape) :=
  #[ref v.object,word r,out.map Tape.value,stored v r (position v r) out]

def answer (v : Arena) (r : UInt64) (pol : RunPolicy) (n : Nat) (m : Memory) : Post := fun ok slots after_ =>
  ∃ t, ok = t.isSome ∧ slots = args v r t ∧ Acquired v r (position v r) pol n m t after_

def base (v : Arena) (r : UInt64) := (Bank.empty.set 0 (ref v.object)).put 1 r
def frame (v : Arena) (r : UInt64) := ((base v r).set 4 (ref v.table)).set 5 (reg v.root)
def active_ (v : Arena) (r : UInt64) (t : Tape) := ((frame v r).set 6 t.path.slot).set 7 (reg t.used)

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (r : UInt64) (z : Nat)
    (pc : Nat) (mem : Memory) (s : Bank) := At p pol q 8 pc mem s (answer v r pol (needed v z) m)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m mem : Memory} {v : Arena} {r : UInt64}
  (g : Layout p q) (granted : Path.Granted pol m (needed v z) (some path) mem)

include g granted

private theorem publish (t : Tape) (same : path.Same t.path) (ready : Current v r t (position v r)) :
    PC p pol q m v r z 4 mem (active_ v r t) := by
  let k := position v r
  let h := handleAt v r k
  obtain ⟨_,out,ran,pos,eq⟩ := Side.worker (m:=mem) (pol:=pol) g.pop v t r k 0 ready
  refine At.advance (g.body.site 4) (ok:=true) (t:=(frame v r).set 2 (some t.value)) (after:=mem) rfl ?_
  refine At.write (g.body.site 5) 3 0 rfl ?_
  refine At.call g.take (g.body.site 6) (fun u => (u.set 2 (some out.value)).set 3 (reg h)) ran rfl
    (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
  refine Resident.dropRef (g.body.site 7) v.table rfl ?_
  exact At.finish (g.body.site 8) (args v r out) rfl ⟨some out,rfl,rfl,.available granted (same.trans eq) pos⟩

theorem fill (tree : Shape v z) : PC p pol q m v r z 2 mem ((frame v r).set 6 path.slot) := by
  let reg_ := region v r path.size
  have bound : path.size < UInt64.size := granted.size ▸ fits v tree
  obtain ⟨_,out,ran,ready,eq⟩ := Spine.worker (m:=mem) (pol:=pol) g.descend reg_ ⟨path,0⟩ (from_root tree)
    (init_ready path bound) (init_room path granted.size)
  refine At.write (g.body.site 2) 7 0 rfl ?_
  refine At.call g.spine (g.body.site 3) (fun u => (u.set 6 out.path.slot).set 7 (reg out.used))
    ran rfl (by exact Nat.le_refl 5) (restore_pair (by simp) (by simp) rfl) ?_
  exact publish g granted out eq.toSame (Current.transfer ready eq.toSame)

end Start

end Traversal

end ViveProofs.Libraries.BTree
