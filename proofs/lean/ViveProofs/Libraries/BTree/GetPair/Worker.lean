-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Delegate
import ViveProofs.Libraries.BTree.Entry.Find.Worker
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace GetPair

def code (find : String) : List Instr :=
  [.step (.set 3 (.lit 0)) 1 1,
   .step (.set 4 (.lit 0)) 2 2,
   .step (.set 5 (.lit 0)) 3 3,
   .step (.borrow 6 0 ⟨true,[1]⟩) 4 4,
   .step (.borrow 7 0 ⟨true,[0]⟩) 5 5,
   .step (.scalar 8 (.project 0 ⟨true,[3]⟩)) 6 6,
   .step (.call find [] [7,6,1,8,3,4,5] []) 10 11,
   .step (.borrowCell 2 6 (.reg 5)) 12 13,
   .ret true,
   .ret false,
   .step (.endLoans [7]) 7 7,
   .step (.endLoans [6,7]) 9 9,
   .step (.endLoans [6]) 8 8,
   .step (.endLoans [6]) 9 9]

abbrev Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) :=
  Delegate p q code 6 (fun t => Entry.Find.Layout p t projection)

def inspect (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : Option (Layout p q pr) :=
  delegate p q 6 code 6 (fun t => Entry.Find.inspect p t pr)

def args (v : Arena) (needle : Value) (pair : Option Value) := #[ref v.object,ref needle,pair]

def slots {v : Arena} (x : Lookup v) (pair : Option Value) (s : Bank) :=
  ((s.set 0 (ref v.object)).set 1 (ref x.needle)).set 2 pair

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {v : Arena}
  (g : Layout p q v.projection)
include g

theorem worker (x : Lookup v) (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v x.needle none)) m x.rank.isSome
      (args v x.needle (binding v.toStore x.rank)) m := by
  obtain ⟨k,cut⟩ := (Entry.query x).exists_cut
  let needle : Entry.Needle v := ⟨x,k,cut⟩
  obtain ⟨_,b,a,i,hit,ran,sel⟩ := Entry.Find.worker (m:=m) (pol:=pol) g.inner needle valid
  rw [show x.rank.isSome = b from sel.happens.symm]
  apply Produces.returns
  refine Produces.start g.body (n:=9) (s:=slots x none Bank.empty) ?_ rfl
  refine At.set (g.body.site 0) 0 rfl ?_
  refine At.set (g.body.site 1) 0 rfl ?_
  refine At.set (g.body.site 2) 0 rfl ?_
  refine At.borrow (g.body.site 3) v.entries rfl ?_
  refine At.borrow (g.body.site 4) v.table rfl ?_
  refine At.write (g.body.site 5) 8 v.root.toUInt64 rfl ?_
  refine At.call g.target (g.body.site 6) (fun s => ((s.set 3 (reg a)).set 4 (reg i)).put 5 hit)
    ran rfl (Resident.restore_three rfl) ?_
  cases sel with
  | absent no _ =>
    refine At.endLoans (g.body.site 11) rfl ?_
    refine At.finish (g.body.site 9) (args v x.needle none) rfl ?_
    change x.rank = none at no
    simp [no,binding,Post.exact]
  | found node low eq =>
    refine At.clear (g.body.site 10) 7 rfl ?_
    refine v.toStore.borrow (g.body.site 7) (node.points low).rank (.inl rfl) rfl ?_
    refine At.clear (g.body.site 12) 6 rfl ?_
    refine At.finish (g.body.site 8) (args v x.needle (ref (v.pair (node.rank i)))) rfl ?_
    change x.rank = some (node.rank i) at eq
    simp [eq,binding,ref,Post.exact]

theorem correct (needle : Value) (ready : v.projection.Ready needle) (valid : Valid v) :
    ∃ fuel rank, Returns p pol fuel (Machine.frame q (args v needle none)) m rank.isSome
      (args v needle (binding v.toStore rank)) m ∧
      ∀ i, rank = some i ↔ i < v.n ∧ v.Tied needle i := by
  obtain ⟨x,rfl⟩ := Lookup.exists_ v needle ready
  obtain ⟨fuel,ran⟩ := worker (m:=m) (pol:=pol) g x valid
  exact ⟨fuel,x.rank,ran,x.exact_⟩

end GetPair

end ViveProofs.Libraries.BTree
