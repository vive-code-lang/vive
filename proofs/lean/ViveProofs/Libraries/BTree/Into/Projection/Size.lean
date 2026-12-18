-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Projection.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Projection

namespace Size

theorem count (g : Count.Layout p q) (v : Arena) :
    ∃ cost, Returns p pol cost (Machine.frame q #[ref (wrap v.object),none]) m true #[ref (wrap v.object),reg v.n] m := by
  obtain ⟨_,len⟩ := Length.count (p:=p) (m:=m) (pol:=pol) g.inner.down v
  apply Produces.returns
  refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (ref (wrap v.object))) ?_ rfl
  refine At.borrow (g.body.site 0) v.object rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 1 (reg v.n)) len rfl (restore_set rfl) ?_
  refine At.clear (g.body.site 3) 2 rfl ?_
  exact At.finish (g.body.site 2) #[ref (wrap v.object),reg v.n] rfl ⟨rfl,rfl,rfl⟩

end Size

namespace IsEmpty

def code (name : String) : List Instr :=
  [.step (.call name [] [0, 2] []) 1 1,
   .step (.scalar 1 (.integer ⟨.eq,IntDomain.word.rep,.word⟩ (.reg 2) (.lit 0))) 2 2,
   .ret true]

def body (set : Bool) (p : Checked) (q : CheckedProc) :=
  if set then Count.Layout p q else PLift (Body q Length.code 1)
def read (p : Checked) : (set : Bool) → (q : CheckedProc) → Option (body set p q)
  | true => Count.inspect p
  | false => fun q => body? q Length.code 1

abbrev Layout (p : Checked) (q : CheckedProc) (set : Bool) := Delegate p q code 1 (body set p)
def inspect (p : Checked) (q : CheckedProc) (set : Bool) := delegate p q 0 code 1 (read p set)

theorem worker {set : Bool} (g : Layout p q set) (v : Arena) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[ref (Create.source v set),none]) m true
      #[ref (Create.source v set),word (if v.n = 0 then 1 else 0)] m := by
  let obj := ref (Create.source v set)
  have inner : ∃ k, Returns p pol k (Machine.frame g.target.proc #[obj,none]) m true #[obj,reg v.n] m := by
    cases set
    · exact Length.count g.inner.down v
    · exact Size.count g.inner v
  obtain ⟨_,len⟩ := inner
  let a := Bank.empty.set 0 obj
  let b := a.set 2 (reg v.n)
  let val : UInt64 := if v.n = 0 then 1 else 0
  apply Produces.returns
  refine Produces.start g.body (n:=3) (s:=a) ?_ rfl
  refine At.call g.target (g.body.site 0) (·.set 2 (reg v.n)) len rfl (restore_set rfl) ?_
  refine At.write (g.body.site 1) 1 val ?_ ?_
  · have test : (IntOp.mk .eq IntDomain.word.rep .word).eval v.n.toUInt64 0 = some val := by
      have same : (v.n : Int) = 0 ↔ v.n = 0 := by omega
      by_cases h : v.n = 0 <;>
        simp +decide [IntOp.eval,IntDomain.decode_word,UInt64.toNat_ofNat_of_lt' v.toStore.fit,val,same,h]
    change runOp pol (packed 3 b) m (.scalar 1 (.integer ⟨.eq,IntDomain.word.rep,.word⟩ (.reg 2) (.lit 0))) =
      .ok ⟨true,packed 3 (b.put 1 val),m⟩
    rw [runOp,scalarResult,show readInteger (packed 3 b) (.reg 2) = .ok v.n.toUInt64 from rfl,
      show readInteger (packed 3 b) (.lit 0) = .ok 0 from rfl]
    simp only [bind,Except.bind,pure,Except.pure,test,Option.map]
    rfl
  · exact At.finish (g.body.site 2) #[obj,word val] rfl ⟨rfl,rfl,rfl⟩

end IsEmpty

end Projection

end Into

end ViveProofs.Libraries.BTree
