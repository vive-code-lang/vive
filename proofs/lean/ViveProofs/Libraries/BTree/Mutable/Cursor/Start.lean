-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Cursor.Step
import ViveProofs.Libraries.BTree.Traversal.Allocation

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable.Cursor

open Traversal Entry

/-- Owning cursors defer the first step until they lend a value. -/
inductive Opened (v : Arena) (r : UInt64) (k : Nat) (pol : RunPolicy) (n : Nat) (m : Memory) : Option Tape → Memory → Prop where
  | ready (receipt : Path.Granted pol m n (some orig) mem) (same : orig.Same out.path)
      (pos : Current v r out k) : Opened v r k pol n m (some out) mem
  | refused (receipt : Path.Granted pol m n none mem) : Opened v r k pol n m none mem

theorem Opened.success (h : Opened v r k pol n m out mem) :
    out.isSome = true ↔ n = 0 ∨ Resident.Stable.Scratch.permits pol m n := by
  cases h with
  | ready receipt _ _ => exact receipt.success
  | refused receipt => exact receipt.success

def openPost (args : Option Tape → Slots) (v : Arena) (r : UInt64) (k : Nat)
    (pol : RunPolicy) (z : Nat) (m : Memory) : Post := fun ok vals mem =>
  ∃ out, ok = out.isSome ∧ vals = args out ∧ Opened v r k pol (needed v z) m out mem

namespace Edge

def code (path spine : String) : List Instr :=
  [.step (.unpack 0 [8,9,10,11,12,13,14,15]) 1 1,
   .step (.borrow 4 8 ⟨false,[]⟩) 2 2,
   .step (.set 5 (.reg 11)) 3 3,
   .step (.call path [] [4,5,3] []) 4 13,
   .step (.set 6 (.lit 0)) 5 5,
   .step (.call spine [] [4,3,6,11,1] []) 14 15,
   .step (.set 7 (.reg 1)) 7 7,
   .step (.pack 0 [8,9,10,11,12,13,14,15]) 8 8,
   .step (.pack 2 [0,3,6,7]) 9 9,
   .ret true,
   .step (.drop 3) 11 11,
   .step (.pack 0 [8,9,10,11,12,13,14,15]) 12 12,
   .ret false,
   .step (.endLoans [4]) 11 11,
   .step (.endLoans [4]) 6 6,
   .step (.endLoans [4]) 10 10]

structure Layout (p : Checked) (q : CheckedProc) where
  path : Target p
  spine : Target p
  body : Body q (code path.name spine.name) 13
  allocate : Body path.proc Path.code 4
  descend : Spine.Layout p spine.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 3
  let b ← target p q 5
  return ⟨a,b,(← body? q (code a.name b.name) 13).down,(← body? a.proc Path.code 4).down,← Spine.inspect p b.proc⟩

def args (v : Arena) (r : UInt64) : Option Tape → Slots
  | none => #[some v.object,word r,none]
  | some t => #[none,word r,some (image v r t)]

theorem worker (w : Layout p q) (r : UInt64) (tree : Shape v z) :
    Produces p pol (Machine.frame q (args v r none)) m (openPost (args v r) v r (first r 0 v.n) pol z m) := by
  let init := (Bank.empty.set 0 (some v.object)).put 1 r
  obtain ⟨_,s,mem,get,receipt⟩ := Path.worker (p:=p) (pol:=pol) (m:=m) w.allocate v tree
  refine Produces.start w.body (n:=16) (s:=init) ?_ rfl
  refine Records.unpack (w.body.site 0) (Replace.original v) rfl ?_
  refine At.borrow (w.body.site 1) v.table rfl ?_
  refine At.set (w.body.site 2) v.root.toUInt64 rfl ?_
  refine At.call w.path (w.body.site 3) (·.set 3 (s.bind Resident.Stable.Indices.slot)) get rfl (restore_set rfl) ?_
  cases s with
  | none =>
    refine At.clear (w.body.site 13) 4 rfl ?_
    refine Records.pack (w.body.site 11) (Replace.original v) rfl ?_
    exact At.finish (w.body.site 12) (args v r none) rfl ⟨none,rfl,rfl,.refused receipt⟩
  | some path =>
    let zone := region v r path.size
    have fit : path.size < UInt64.size := receipt.size ▸ fits v tree
    obtain ⟨_,out,ran,ready,eq⟩ := Spine.worker (pol:=pol) (m:=mem) w.descend zone ⟨path,0⟩
      (from_root tree) (init_ready path fit) (init_room path receipt.size)
    refine At.set (w.body.site 4) 0 rfl ?_
    refine At.call w.spine (w.body.site 5) (fun b => (b.set 3 out.path.slot).set 6 (reg out.used))
      ran rfl (restore_pair rfl) ?_
    refine At.clear (w.body.site 14) 4 rfl ?_
    refine At.set (w.body.site 6) r rfl ?_
    refine Records.pack (w.body.site 7) (Replace.original v) rfl ?_
    refine Records.pack (w.body.site 8) (fields v.object r out) rfl ?_
    exact At.finish (w.body.site 9) (args v r out) rfl
      ⟨some out,rfl,rfl,.ready receipt eq.toSame (Current.transfer ready eq.toSame)⟩

end Edge

namespace Start

def code (r : UInt64) (call_ : String) : List Instr :=
  [.step (.set 2 (.lit r)) 1 1,.step (.call call_ [] [0,2,1] []) 2 3,.ret true,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (r : UInt64) := Delegate p q (code r) 1 (Edge.Layout p)
def inspect (p : Checked) (q : CheckedProc) (r : UInt64) := delegate p q 1 (code r) 1 (Edge.inspect p)

def args (v : Arena) (r : UInt64) : Option Tape → Slots
  | none => #[some v.object,none]
  | some t => #[none,some (image v r t)]

theorem worker (g : Layout p q r) (tree : Shape v z) :
    Produces p pol (Machine.frame q (args v r none)) m (openPost (args v r) v r (first r 0 v.n) pol z m) := by
  obtain ⟨_,_,_,_,ran,out,rfl,rfl,pos⟩ := Edge.worker (pol:=pol) (m:=m) g.inner r tree
  refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (some v.object)) ?_ rfl
  refine At.set (g.body.site 0) r rfl ?_
  cases out with
  | none =>
    refine At.call g.target (g.body.site 1) id ran rfl (restore_keep rfl) ?_
    exact At.finish (g.body.site 3) (args v r none) rfl ⟨none,rfl,rfl,pos⟩
  | some t =>
    refine At.call g.target (g.body.site 1) (fun b => (b.set 0 none).set 1 (some (image v r t)))
      ran rfl (restore_pair rfl) ?_
    exact At.finish (g.body.site 2) (args v r t) rfl ⟨some t,rfl,rfl,pos⟩

end Start

end Mutable.Cursor

end ViveProofs.Libraries.BTree
