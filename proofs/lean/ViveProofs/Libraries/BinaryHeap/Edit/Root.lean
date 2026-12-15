-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Edit.Model
import ViveProofs.Libraries.BinaryHeap.Sift.Worker
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BinaryHeap.Edit

open Vive.Core Reference Library IndexedSort
open Resident (Storage)
open StructuralKeys (Plan)

def code (sift : String) : List Instr :=
  [.step (.set 4 (.lit 0)) 1 1,
   .step (.compactClose 2 0) 2 6,
   .step (.len 3 2) 3 3,
   .step (.call sift [] [2, 4, 4, 3] []) 4 3,
   .step (.pack 1 [2]) 5 5,
   .ret true,
   .ret false]

abbrev Root (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q code 3 (fun q => Sift.Layout p q k)
def root? (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 3 code 3 (fun q => Sift.inspect p q k)

def settled (k : Plan) (cap : Nat) (xs : Storage) (m : Memory) : Post := fun ok fields next =>
  ∃ ys, ok=true ∧ fields=#[none,some (object cap ys)] ∧ next=m ∧ Repaired k xs.size xs ys

theorem root (g : Root p q k) (cap : Nat) (c : Cursor) (view : c.close=some xs) (ready : Open k xs) :
    Produces p pol (Machine.frame q #[some (.compact cap c),none]) m (settled k cap xs m) := by
  obtain ⟨_,_,_,mem,ran,ys,rfl,rfl,same,edit,proof⟩ :=
    Sift.worker (pol:=pol) (m:=m) (cap:=cap) (b:=0) (start:=0) (n:=xs.size) g.inner ready.toReady
      (Nat.le_refl _) (Nat.zero_le _)
  subst mem
  let b := Bank.empty.set 0 (some (.compact cap c))
  refine Produces.start g.body (n:=5) (s:=b) ?_ rfl
  refine At.write (g.body.site 0) 4 0 rfl ?_
  let a := b.put 4 0
  refine At.advance (g.body.site 1) (t:=(a.set 0 none).set 2 (some (.buffer cap xs))) (ok:=true) (after:=m) ?_ ?_
  · change runOp pol (packed 5 a) m (.compactClose 2 0)=_
    have h : readCompact (packed 5 a) 0=.ok (cap,c) := rfl
    simp only [runOp,h,bind,Except.bind,pure,Except.pure,view,packed_set]
  refine At.write (g.body.site 2) 3 xs.size.toUInt64 rfl ?_
  refine At.call g.target (g.body.site 3) (·.set 2 (some (.buffer cap ys))) ran rfl (restore_set rfl) ?_
  refine Records.pack (g.body.site 4) [.buffer cap ys] rfl ?_
  exact At.finish (g.body.site 5) #[none,some (object cap ys)] rfl
    ⟨ys,rfl,rfl,rfl,edit.size,edit.ready,proof.moves,proof.fills ready.below.begin rfl⟩

end ViveProofs.Libraries.BinaryHeap.Edit
