-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Find.Worker
import ViveProofs.Libraries.BTree.Entry.Replace.Slot
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Ticket

def code (find : String) : List Instr :=
  [.step (.unpack 0 [14, 15, 16, 17, 18, 19, 20, 21]) 1 1,
   .step (.borrow 7 1 ⟨false,[]⟩) 2 2,
   .step (.set 8 (.reg 17)) 3 3,
   .step (.borrow 12 14 ⟨false,[]⟩) 4 4,
   .step (.borrow 13 15 ⟨false,[]⟩) 5 5,
   .step (.call find [] [12, 13, 7, 8, 5, 6, 9] []) 14 15,
   .step (.stake 15 (.reg 9) 10) 7 11,
   .step (.unpack 10 [11, 3]) 8 8,
   .step (.pack 0 [14, 15, 16, 17, 18, 19, 20, 21]) 9 9,
   .step (.pack 2 [0, 9, 11]) 10 10,
   .ret true,
   .step (.pack 0 [14, 15, 16, 17, 18, 19, 20, 21]) 12 12,
   .step (.pack 4 [0, 5, 6, 1]) 13 13,
   .ret false,
   .step (.endLoans [7, 12, 13]) 6 6,
   .step (.endLoans [7, 12, 13]) 11 11]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 17 (Find.Layout p · key)

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  delegate p q 5 code 17 (Find.inspect p · key)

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
private theorem endSearch {s : Bank} (site : q.code[pc]? = some (.step (.endLoans [7,12,13]) yes no))
    (op : runOp pol (packed n s) m (.endLoans [7,12,13]) =
      .ok ⟨true,packed n (((s.set 7 none).set 12 none).set 13 none),m⟩)
    (next : At p pol q n yes m (((s.set 7 none).set 12 none).set 13 none) P) :
    At p pol q n pc m s P := At.advance site op next

inductive Reply (v : Arena) (a i : Nat) : Option UInt64 → Position → Prop where
  | absent : Reply v a i none (.vacant a i)
  | found (live : k<v.n) : Reply v a i (some (v.slot k).toUInt64) (.occupied k)

/-- Preserve the selected location when converting either search
    result into an owning ticket. -/
theorem complete {v : Arena} (g : Layout p q v.projection) (x : Needle v)
    (res : Reply v a i hit pos) (ran : Returns p pol fuel (Machine.frame g.target.proc (Find.input x)) m
      hit.isSome (Find.args x a i hit) m) :
    ∃ n, Returns p pol n (Machine.frame q (args x)) m pos.hit (result x true pos) m := by
  apply Produces.returns
  let u := (Bank.empty.set 0 (some v.object)).set 1 (some x.needle)
  have initial := Traversal.initialSlots (n:=5) (args x) u rfl (by
    intro j h; simp [u,Bank.set,Bank.empty,show 0≠j by omega,show 1≠j by omega]) 17
  refine Produces.start g.body (n:=22) (s:=u) ?_ initial
  refine Records.unpack (g.body.site 0) (Replace.original v) rfl ?_
  refine At.borrow (g.body.site 1) x.needle rfl ?_
  refine At.set (g.body.site 2) v.root.toUInt64 rfl ?_
  refine At.borrow (g.body.site 3) v.table rfl ?_
  refine At.borrow (g.body.site 4) v.entries rfl ?_
  refine At.call g.target (g.body.site 5) (fun s => ((s.set 5 (reg a)).set 6 (reg i)).set 9 (hit.map Value.word)) ran rfl
    (Resident.restore_three rfl) ?_
  cases res with
  | absent =>
    refine endSearch (g.body.site 15) rfl ?_
    let out := Position.vacant a i
    refine Records.pack (g.body.site 11) (Replace.original v) rfl ?_
    refine Records.pack (g.body.site 12) [v.object,.word a.toUInt64,.word i.toUInt64,x.needle] rfl ?_
    exact At.finish (g.body.site 13) (result x true out) rfl ⟨rfl,rfl,rfl⟩
  | @found k low =>
    refine endSearch (g.body.site 14) rfl ?_
    let out := Position.occupied k
    refine Replace.take v low (g.body.site 6) rfl rfl ?_
    refine Records.unpack (g.body.site 7) [v.key k,v.value k] rfl ?_
    refine Records.pack (g.body.site 8) (Replace.fields v (Replace.hole v k)) rfl ?_
    refine Records.pack (g.body.site 9) [Replace.pending v k,.word (v.slot k).toUInt64,v.key k] rfl ?_
    exact At.finish (g.body.site 10) (result x true out) rfl ⟨rfl,rfl,rfl⟩

theorem recover {v : Arena} (g : Layout p q v.projection) (x : Needle v) (ok : Valid v) :
    ∃ n pos, Returns p pol n (Machine.frame q (args x)) m pos.hit (result x true pos) m ∧ pos.valid x := by
  obtain ⟨_,a,i,hit,ran,res⟩ := Find.worker (m:=m) (pol:=pol) g.inner x ok
  cases res with
  | absent no gap =>
    obtain ⟨_,yes⟩ := complete g x .absent ran
    exact ⟨_,_,yes,no,gap⟩
  | found node low eq =>
    obtain ⟨_,yes⟩ := complete g x (.found (node.points low).rank) ran
    exact ⟨_,_,yes,eq⟩

end Ticket

end Entry

end ViveProofs.Libraries.BTree
