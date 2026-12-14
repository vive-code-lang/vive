-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Find.Worker
import ViveProofs.Libraries.BTree.Entry.Replace.Slot
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Ticket

def code (find : String) : List Instr :=
  [.step (.unpack 0 [13, 14, 15, 16, 17, 18, 19, 20]) 1 1,
   .step (.set 5 (.lit 0)) 2 2,
   .step (.set 6 (.lit 0)) 3 3,
   .step (.set 7 (.lit 0)) 4 4,
   .step (.borrow 8 1 ⟨false,[]⟩) 5 5,
   .step (.borrow 11 13 ⟨false,[]⟩) 6 6,
   .step (.borrow 12 14 ⟨false,[]⟩) 7 7,
   .step (.call find [] [11, 12, 8, 16, 5, 6, 7] []) 16 17,
   .step (.stake 14 (.reg 7) 9) 9 13,
   .step (.unpack 9 [10, 3]) 10 10,
   .step (.pack 0 [13, 14, 15, 16, 17, 18, 19, 20]) 11 11,
   .step (.pack 2 [0, 7, 10]) 12 12,
   .ret true,
   .step (.pack 0 [13, 14, 15, 16, 17, 18, 19, 20]) 14 14,
   .step (.pack 4 [0, 5, 6, 1]) 15 15,
   .ret false,
   .step (.endLoans [8, 11, 12]) 8 8,
   .step (.endLoans [8, 11, 12]) 13 13]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  find : Target p
  body : Body q (code find.name) 16
  findJob : Find.Layout p find.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let find ← target p q 7
  let body ← body? q (code find.name) 16
  return ⟨find,body.down,
    ← Find.inspect p find.proc key⟩

inductive Position where | occupied (rank : Nat) | vacant (node pos : Nat)

def Position.hit : Position → Bool | .occupied _ => true | _ => false
def Position.valid (x : Needle v) : Position → Prop
  | .occupied i => x.rank = some i
  | .vacant a j => x.rank = none ∧ Gap v x.place a j

def occupied (v : Arena) (i : Nat) := Value.record [Replace.pending v i,.word (v.slot i).toUInt64,v.key i]
def vacant (x : Needle v) (a j : Nat) := Value.record [v.object,.word a.toUInt64,.word j.toUInt64,x.needle]
def args (x : Needle v) := #[some v.object,some x.needle,none,none,none]
def result (x : Needle v) (keep : Bool) : Position → Slots
  | .occupied i => #[none,if keep then some x.needle else none,some (occupied v i),some (v.value i),none]
  | .vacant a j => #[none,none,none,none,some (vacant x a j)]
def post (x : Needle v) (m : Memory) : Post :=
  fun ok vals mem => ∃ pos, ok=pos.hit ∧ vals=result x true pos ∧ m=mem ∧ pos.valid x

private theorem endSearch {s : Bank} (site : q.code[pc]? = some (.step (.endLoans [8,11,12]) yes no))
    (op : runOp pol (packed n s) m (.endLoans [8,11,12]) =
      .ok ⟨true,packed n (((s.set 8 none).set 11 none).set 12 none),m⟩)
    (next : At p pol q n yes m (((s.set 8 none).set 11 none).set 12 none) P) :
    At p pol q n pc m s P := At.advance site op next

theorem recover {v : Arena} (g : Layout p q v.projection) (x : Needle v) (ok : Valid v) :
    ∃ n pos, Returns p pol n (Machine.frame q (args x)) m pos.hit (result x true pos) m ∧ pos.valid x := by
  obtain ⟨_,b,a,i,hit,ran,res⟩ := Find.worker (m:=m) (pol:=pol) g.findJob x ok
  have proof : Produces p pol (Machine.frame q (args x)) m (post x m) := by
    let u := (Bank.empty.set 0 (some v.object)).set 1 (some x.needle)
    have initial := Traversal.initialSlots (n:=5) (args x) u rfl (by
      intro j h; simp [u,Bank.set,Bank.empty,show 0≠j by omega,show 1≠j by omega]) 16
    refine Produces.start g.body (n:=21) (s:=u) ?_ initial
    refine Records.unpack (g.body.site 0) (Replace.original v) rfl ?_
    refine At.set (g.body.site 1) 0 rfl ?_
    refine At.set (g.body.site 2) 0 rfl ?_
    refine At.set (g.body.site 3) 0 rfl ?_
    refine At.borrow (g.body.site 4) x.needle rfl ?_
    refine At.borrow (g.body.site 5) v.table rfl ?_
    refine At.borrow (g.body.site 6) v.entries rfl ?_
    refine At.call g.find (g.body.site 7) (fun s => ((s.set 5 (reg a)).set 6 (reg i)).put 7 hit) ran rfl
      (Resident.restore_three rfl) ?_
    cases res with
    | absent no gap =>
      refine endSearch (g.body.site 17) rfl ?_
      let out := Position.vacant a i
      refine Records.pack (g.body.site 13) (Replace.original v) rfl ?_
      refine Records.pack (g.body.site 14) [v.object,.word a.toUInt64,.word i.toUInt64,x.needle] rfl ?_
      exact At.finish (g.body.site 15) (result x true out) rfl ⟨out,rfl,rfl,rfl,no,gap⟩
    | found node low eq =>
      refine endSearch (g.body.site 16) rfl ?_
      let k := node.rank i
      let out := Position.occupied k
      refine Replace.take v (node.points low).rank (g.body.site 8) rfl rfl ?_
      refine Records.unpack (g.body.site 9) [v.key k,v.value k] rfl ?_
      refine Records.pack (g.body.site 10) (Replace.fields v (Replace.hole v k)) rfl ?_
      refine Records.pack (g.body.site 11) [Replace.pending v k,.word (v.slot k).toUInt64,v.key k] rfl ?_
      exact At.finish (g.body.site 12) (result x true out) rfl ⟨out,rfl,rfl,rfl,eq⟩
  obtain ⟨n,_,_,_,run_,pos,rfl,rfl,rfl,h⟩ := proof
  exact ⟨n,pos,run_,h⟩

end Ticket

end Entry

end ViveProofs.Libraries.BTree
