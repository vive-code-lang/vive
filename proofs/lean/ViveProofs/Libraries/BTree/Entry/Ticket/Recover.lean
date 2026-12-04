-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Find.Worker
import ViveProofs.Libraries.BTree.Entry.Replace.Slot
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Ticket

def code (find : String) : List Instr :=
  [.step (.unpack 0 [5, 6, 7, 8, 9, 10, 11, 12]) 1 1,
   .step (.set 14 (.lit 0)) 2 2,
   .step (.set 15 (.lit 0)) 3 3,
   .step (.set 16 (.lit 0)) 4 4,
   .step (.borrow 13 1 ⟨false,[]⟩) 5 5,
   .step (.call find [] [5, 6, 13, 8, 14, 15, 16] []) 6 12,
   .step (.stake 6 (.reg 16) 17) 7 12,
   .step (.drop 13) 8 8,
   .step (.unpack 17 [18, 3]) 9 9,
   .step (.pack 0 [5, 6, 7, 8, 9, 10, 11, 12]) 10 10,
   .step (.pack 2 [0, 16, 18]) 11 11,
   .ret true,
   .step (.drop 13) 13 13,
   .step (.pack 0 [5, 6, 7, 8, 9, 10, 11, 12]) 14 14,
   .step (.pack 4 [0, 14, 15, 1]) 15 15,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  find : Target p
  body : Body q (code find.name) 14
  findJob : Find.Layout p find.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let find ← target p q 5
  let body ← body? q (code find.name) 14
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

theorem recover {v : Arena} (g : Layout p q v.projection) (x : Needle v) (ok : Valid v) :
    ∃ n pos, Returns p pol n (Machine.frame q (args x)) m pos.hit (result x true pos) m ∧ pos.valid x := by
  obtain ⟨_,b,a,i,hit,ran,res⟩ := Find.worker (m:=m) (pol:=pol) g.findJob x ok
  have proof : Produces p pol (Machine.frame q (args x)) m (post x m) := by
    let u := (Bank.empty.set 0 (some v.object)).set 1 (some x.needle)
    have initial := Traversal.initialSlots (n:=5) (args x) u rfl (by
      intro j h; simp [u,Bank.set,Bank.empty,show 0≠j by omega,show 1≠j by omega]) 14
    refine Produces.start g.body (n:=19) (s:=u) ?_ initial
    refine Records.unpack (g.body.site 0) (Replace.original v) rfl ?_
    refine At.write (g.body.site 1) 14 0 rfl ?_
    refine At.write (g.body.site 2) 15 0 rfl ?_
    refine At.write (g.body.site 3) 16 0 rfl ?_
    refine At.borrow (g.body.site 4) x.needle rfl ?_
    refine At.call g.find (g.body.site 5) (fun s => ((s.set 14 (reg a)).set 15 (reg i)).put 16 hit) ran rfl
      (by exact Nat.le_refl 7) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
    cases res with
    | absent no gap =>
      let out := Position.vacant a i
      refine Resident.dropRef (g.body.site 12) x.needle rfl ?_
      refine Records.pack (g.body.site 13) (Replace.original v) rfl ?_
      refine Records.pack (g.body.site 14) [v.object,.word a.toUInt64,.word i.toUInt64,x.needle] rfl ?_
      exact At.finish (g.body.site 15) (result x true out) rfl ⟨out,rfl,rfl,rfl,no,gap⟩
    | found node low eq =>
      let k := node.rank i
      let out := Position.occupied k
      refine Replace.take v (node.points low).rank (g.body.site 6) rfl rfl ?_
      refine Resident.dropRef (g.body.site 7) x.needle rfl ?_
      refine Records.unpack (g.body.site 8) [v.key k,v.value k] rfl ?_
      refine Records.pack (g.body.site 9) (Replace.fields v (Replace.hole v k)) rfl ?_
      refine Records.pack (g.body.site 10) [Replace.pending v k,.word (v.slot k).toUInt64,v.key k] rfl ?_
      exact At.finish (g.body.site 11) (result x true out) rfl ⟨out,rfl,rfl,rfl,eq⟩
  obtain ⟨n,_,_,_,run_,pos,rfl,rfl,rfl,h⟩ := proof
  exact ⟨n,pos,run_,h⟩

end Ticket

end Entry

end ViveProofs.Libraries.BTree
