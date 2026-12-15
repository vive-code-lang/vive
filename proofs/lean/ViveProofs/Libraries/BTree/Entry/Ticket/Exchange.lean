-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Ticket.Recover
import ViveProofs.Libraries.BTree.Entry.Replace.Restore

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry.Ticket.Exchange

def code (lookup put : String) : List Instr :=
  [.step (.call lookup [] [0,1,4,5,3] []) 1 5,
   .step (.unpack 4 [0,6,2]) 2 2,
   .step (.call put [] [0,6,1,5] []) 4 3,
   .jump 2,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  lookup : Target p
  put : Target p
  body : Body q (code lookup.name put.name) 3
  lookupJob : Ticket.Layout p lookup.proc key
  putJob : Replace.Restore.Layout p put.proc

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let lookup ← target p q 0
  let put ← target p q 2
  return ⟨lookup,put,(← body? q (code lookup.name put.name) 3).down,
    ← Ticket.inspect p lookup.proc key,← Replace.Restore.inspect p put.proc⟩

def args (x : Needle v) := #[some v.object,some x.needle,none,none]

def updated (x : Needle v) (yes : x.rank = some i) :=
  let live := (x.exact_ i).mp yes
  Replace.tree v i live.1 (v.value i) (Replace.Keys.replace v.toStore x.ready live.2)

theorem pair (x : Needle v) (yes : x.rank = some i) (j : Nat) :
    (updated x yes).pair j = if i=j then .record [x.needle,v.value i] else v.pair j := by
  have live := (x.exact_ i).mp yes
  simp only [updated]
  rw [Replace.at_ live.1 (v.value i) j (Replace.Keys.replace v.toStore x.ready live.2)]
  by_cases eq : i=j <;> simp [Replace.Keys.replace,eq]

inductive Result (x : Needle v) : Bool → Slots → Prop
  | hit (yes : x.rank = some i) (valid : Valid (updated x yes)) :
      Result x true #[some (updated x yes).object,none,some (v.key i),none]
  | miss (no : x.rank = none) (gap : Gap v x.place a j) :
      Result x false #[none,none,none,some (vacant x a j)]

def post (x : Needle v) (m : Memory) : Post := fun ok out mem => Result x ok out ∧ mem=m

/-- A matching candidate can use the slot just cleared. Restoration succeeds
    on its first call without releasing either key or changing memory. -/
theorem worker {v : Arena} (g : Layout p q v.projection) (x : Needle v) (ok : Valid v) :
    Produces p pol (Machine.frame q (args x)) m (post x m) := by
  obtain ⟨_,pos,ran,valid⟩ := recover (pol:=pol) (m:=m) g.lookupJob x ok
  let u := (Bank.empty.set 0 (some v.object)).set 1 (some x.needle)
  refine Produces.start g.body (n:=7) (s:=u) ?_ rfl
  cases pos with
  | vacant a j =>
    refine At.call g.lookup (g.body.site 0) (fun z => ((z.set 0 none).set 1 none).set 3 (some (vacant x a j))) ran rfl
      (Resident.restore_three rfl) ?_
    exact At.finish (g.body.site 5) #[none,none,none,some (vacant x a j)] rfl ⟨.miss valid.1 valid.2,rfl⟩
  | occupied i =>
    have yes : x.rank = some i := valid
    have live := (x.exact_ i).mp yes
    let ks := Replace.Keys.replace v.toStore x.ready live.2
    have here : ks.key i = x.needle := by simp [ks,Replace.Keys.replace]
    obtain ⟨_,put⟩ := Replace.Restore.worker (pol:=pol) (m:=m) g.putJob v live.1 (v.value i) ks
    simp only [Replace.Restore.args,here] at put
    refine At.call g.lookup (g.body.site 0) (fun z => ((z.set 0 none).set 4 (some (occupied v i))).set 5 (some (v.value i))) ran rfl
      (Resident.restore_three rfl) ?_
    refine Records.unpack (g.body.site 1) [Replace.pending v i,.word (v.slot i).toUInt64,v.key i] rfl ?_
    refine At.call g.put (g.body.site 2) (fun z => ((z.set 0 (some (updated x yes).object)).set 1 none).set 5 none) put rfl
      (Resident.restore_three rfl) ?_
    exact At.finish (g.body.site 4) #[some (updated x yes).object,none,some (v.key i),none] rfl
      ⟨.hit yes (Replace.valid live.1 (v.value i) ok ks),rfl⟩

end Entry.Ticket.Exchange

end ViveProofs.Libraries.BTree
