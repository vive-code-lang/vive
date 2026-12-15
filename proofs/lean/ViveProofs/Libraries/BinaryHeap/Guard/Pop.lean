-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Delegate
import ViveProofs.Libraries.BinaryHeap.Guard.Loan
import ViveProofs.Libraries.BinaryHeap.Pop.Worker

namespace ViveProofs.Libraries.BinaryHeap.Guard

open Vive.Core Reference Library IndexedSort
open StructuralKeys (Plan)
open Resident (Storage)

def popCode (pop : String) : List Instr :=
  [.step (.unpack 0 [1]) 1 1,
   .step (.call pop [] [1, 2] []) 2 3,
   .ret true,
   .step (.pack 0 [1]) 4 4,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q popCode 0 (fun q => Pop.Layout p q k)
def inspect (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 1 popCode 0 (fun q => Pop.inspect p q k)

def args (cap : Nat) (xs : Storage) := #[some (image cap xs),none,none]
def out (cap : Nat) (xs : Storage) (item : Option Value) := #[none,some (object cap xs),item]

def post (key : Plan) (cap : Nat) (xs : Storage) (m : Memory) : Post := fun ok fields after =>
  ∃ ys item, fields=(if ok then out cap ys item else args cap xs) ∧ after=m ∧ Pop.Outcome key xs ok ys item

theorem pop (g : Layout p q key) (ok : Ordered key xs) (cap : Nat) :
    Produces p pol (Machine.frame q (args cap xs)) m (post key cap xs m) := by
  obtain ⟨_,_,_,mem,ran,ys,item,rfl,same,h⟩ := Pop.worker (pol:=pol) (m:=m) g.inner ok cap
  subst mem
  refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (some (image cap xs))) ?_ rfl
  refine Records.unpack (g.body.site 0) [object cap xs] rfl ?_
  refine At.call g.target (g.body.site 1) (fun b => (b.set 1 (some (object cap ys))).set 2 item)
    ran rfl (restore_pair rfl) ?_
  cases h with
  | empty zero =>
    refine Records.pack (g.body.site 3) [object cap xs] rfl ?_
    exact At.finish (g.body.site 4) (args cap xs) rfl ⟨xs,none,rfl,rfl,.empty zero⟩
  | root live done => exact At.finish (g.body.site 2) (out cap ys _) rfl ⟨ys,_,rfl,rfl,.root live done⟩

end ViveProofs.Libraries.BinaryHeap.Guard
