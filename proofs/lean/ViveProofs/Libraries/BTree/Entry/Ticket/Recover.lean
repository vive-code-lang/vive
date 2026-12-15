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
   .step (.borrow 7 1 ⟨false,[]⟩) 2 2,
   .step (.borrow 11 13 ⟨false,[]⟩) 3 3,
   .step (.borrow 12 14 ⟨false,[]⟩) 4 4,
   .step (.call find [] [11, 12, 7, 16, 5, 6, 8] []) 13 14,
   .step (.stake 14 (.reg 8) 9) 6 10,
   .step (.unpack 9 [10, 3]) 7 7,
   .step (.pack 0 [13, 14, 15, 16, 17, 18, 19, 20]) 8 8,
   .step (.pack 2 [0, 8, 10]) 9 9,
   .ret true,
   .step (.pack 0 [13, 14, 15, 16, 17, 18, 19, 20]) 11 11,
   .step (.pack 4 [0, 5, 6, 1]) 12 12,
   .ret false,
   .step (.endLoans [7, 11, 12]) 5 5,
   .step (.endLoans [7, 11, 12]) 10 10]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 16 (Find.Layout p · key)

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  delegate p q 4 code 16 (Find.inspect p · key)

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
private theorem endSearch {s : Bank} (site : q.code[pc]? = some (.step (.endLoans [7,11,12]) yes no))
    (op : runOp pol (packed n s) m (.endLoans [7,11,12]) =
      .ok ⟨true,packed n (((s.set 7 none).set 11 none).set 12 none),m⟩)
    (next : At p pol q n yes m (((s.set 7 none).set 11 none).set 12 none) P) :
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
    intro j h; simp [u,Bank.set,Bank.empty,show 0≠j by omega,show 1≠j by omega]) 16
  refine Produces.start g.body (n:=21) (s:=u) ?_ initial
  refine Records.unpack (g.body.site 0) (Replace.original v) rfl ?_
  refine At.borrow (g.body.site 1) x.needle rfl ?_
  refine At.borrow (g.body.site 2) v.table rfl ?_
  refine At.borrow (g.body.site 3) v.entries rfl ?_
  refine At.call g.target (g.body.site 4) (fun s => ((s.set 5 (reg a)).set 6 (reg i)).set 8 (hit.map Value.word)) ran rfl
    (Resident.restore_three rfl) ?_
  cases res with
  | absent =>
    refine endSearch (g.body.site 14) rfl ?_
    let out := Position.vacant a i
    refine Records.pack (g.body.site 10) (Replace.original v) rfl ?_
    refine Records.pack (g.body.site 11) [v.object,.word a.toUInt64,.word i.toUInt64,x.needle] rfl ?_
    exact At.finish (g.body.site 12) (result x true out) rfl ⟨rfl,rfl,rfl⟩
  | @found k low =>
    refine endSearch (g.body.site 13) rfl ?_
    let out := Position.occupied k
    refine Replace.take v low (g.body.site 5) rfl rfl ?_
    refine Records.unpack (g.body.site 6) [v.key k,v.value k] rfl ?_
    refine Records.pack (g.body.site 7) (Replace.fields v (Replace.hole v k)) rfl ?_
    refine Records.pack (g.body.site 8) [Replace.pending v k,.word (v.slot k).toUInt64,v.key k] rfl ?_
    exact At.finish (g.body.site 9) (result x true out) rfl ⟨rfl,rfl,rfl⟩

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
