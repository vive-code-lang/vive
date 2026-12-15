-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Cursor.Start
import ViveProofs.Libraries.BTree.Traversal.Seek.Build

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable.Cursor.Seek

open Traversal

def code (r : UInt64) (search : String) : List Instr :=
  [.step (.borrow 4 1 ⟨false,[]⟩) 1 1,
   .step (.set 5 (.lit r)) 2 2,
   .step (.borrow 6 0 ⟨false,[0]⟩) 3 3,
   .step (.borrow 7 0 ⟨false,[1]⟩) 4 4,
   .step (.scalar 8 (.project 0 ⟨false,[3]⟩)) 5 5,
   .step (.call search [] [6,7,4,8,2,5,9,10] []) 10 11,
   .step (.drop 4) 7 7,
   .step (.pack 3 [0,9,10,5]) 8 8,
   .ret true,.ret false,
   .step (.endLoans [6,7]) 6 6,
   .step (.endLoans [4,6,7]) 9 9]

abbrev Layout (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) (r : UInt64) :=
  Delegate p q (code r) 7 (fun t => Traversal.Seek.Walk p t plan)

def inspect (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) (r : UInt64) :=
  delegate p q 5 (code r) 7 (fun t => Traversal.Seek.walk? p t plan)

def args {v : Arena} (x : Query v) : Option Tape → Slots
  | none => #[some v.object,some x.needle,word x.exclusive,none]
  | some t => #[none,some x.needle,word x.exclusive,some (image v x.reverse t)]

theorem worker {v : Arena} (x : Query v) (g : Layout p q v.projection x.reverse) (cut : x.Cut k) (tree : Shape v z) :
    Produces p pol (Machine.frame q (args x none)) m (openPost (args x) v x.reverse k pol z m) := by
  obtain ⟨_,out,mem,get,built⟩ := Traversal.Seek.build (m:=m) (pol:=pol) g.inner x cut tree
  let s := ((Bank.empty.set 0 (some v.object)).set 1 (some x.needle)).put 2 x.exclusive
  refine Produces.start g.body (n:=11) (s:=s) ?_ rfl
  refine At.borrow (g.body.site 0) x.needle rfl ?_
  refine At.set (g.body.site 1) x.reverse rfl ?_
  refine At.borrow (g.body.site 2) v.table rfl ?_
  refine At.borrow (g.body.site 3) v.entries rfl ?_
  refine At.write (g.body.site 4) 8 v.root.toUInt64 rfl ?_
  refine At.call g.target (g.body.site 5) (fun b => (b.set 9 (out.bind (·.path.slot))).set 10
    (out.bind (fun t => reg t.used))) get rfl (restore_pair rfl) ?_
  cases built with
  | unavailable receipt =>
    refine At.advance (g.body.site 11) (ok:=true) (t:=(s.put 5 x.reverse).set 8 (reg v.root)) (after:=mem) rfl ?_
    exact At.finish (g.body.site 9) (args x none) rfl ⟨none,rfl,rfl,.refused receipt⟩
  | @ready orig _ t receipt pos =>
    have ready : Current v x.reverse t k := by
      unfold Current
      rw [pos.same.size]
      exact pos.ready
    let u := ((((s.set 4 (ref x.needle)).put 5 x.reverse).set 8 (reg v.root)).set 9 t.path.slot).set 10 (reg t.used)
    refine At.advance (g.body.site 10) (ok:=true) (t:=u) (after:=mem) rfl ?_
    refine Resident.dropRef (g.body.site 6) x.needle rfl ?_
    refine Records.pack (g.body.site 7) (fields v.object x.reverse t) rfl ?_
    exact At.finish (g.body.site 8) (args x t) rfl
      ⟨some t,rfl,rfl,.ready receipt pos.same ready⟩

end Mutable.Cursor.Seek

end ViveProofs.Libraries.BTree
