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
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (ref (wrap v.object))) ?_ rfl
  refine At.borrow (g.body.site 0) v.object rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 1 (reg v.n)) len rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine At.clear (g.body.site 3) 2 rfl (At.jump (g.body.site 4) ?_)
  exact At.finish (g.body.site 2) #[ref (wrap v.object),reg v.n] rfl ⟨rfl,rfl,rfl⟩

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q Length.wrapper 1 (Count.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 0 Length.wrapper 1 (Count.inspect p)

theorem worker (g : Layout p q) (v : Arena) :
    ∃ cost, Returns p pol cost (Machine.frame q #[ref (wrap v.object),none]) m true #[ref (wrap v.object),reg v.n] m := by
  obtain ⟨_,len⟩ := count (m:=m) (pol:=pol) g.inner v
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (ref (wrap v.object))) ?_ rfl
  refine At.call g.target (g.body.site 0) (·.set 2 (reg v.n)) len rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine At.write (g.body.site 1) 1 v.n.toUInt64 rfl ?_
  refine At.clear (g.body.site 2) 2 rfl ?_
  exact At.finish (g.body.site 3) #[ref (wrap v.object),reg v.n] rfl ⟨rfl,rfl,rfl⟩

end Size

namespace IsEmpty

def code (name : String) : List Instr :=
  [.step (.call name [] [0, 2] []) 1 3,
   .step (.select .eq 1 (.reg 2) (.lit 0) (.lit 1) (.lit 0)) 2 2,
   .ret true,
   .ret false]

def body (set : Bool) (p : Checked) := if set then Size.Layout p else Length.Layout p
def read (p : Checked) : (set : Bool) → (q : CheckedProc) → Option (body set p q)
  | true => Size.inspect p
  | false => Length.inspect p

abbrev Layout (p : Checked) (q : CheckedProc) (set : Bool) := Delegate p q code 1 (body set p)
def inspect (p : Checked) (q : CheckedProc) (set : Bool) := delegate p q 0 code 1 (read p set)

theorem worker {set : Bool} (g : Layout p q set) (v : Arena) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[ref (Create.source v set),none]) m true
      #[ref (Create.source v set),word (if v.n = 0 then 1 else 0)] m := by
  let obj := ref (Create.source v set)
  have inner : ∃ k, Returns p pol k (Machine.frame g.target.proc #[obj,none]) m true #[obj,reg v.n] m := by
    cases set
    · exact Length.worker g.inner v
    · exact Size.worker g.inner v
  obtain ⟨_,len⟩ := inner
  let a := Bank.empty.set 0 obj
  let b := a.set 2 (reg v.n)
  let val : UInt64 := if v.n = 0 then 1 else 0
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=3) (s:=a) ?_ rfl
  refine At.call g.target (g.body.site 0) (·.set 2 (reg v.n)) len rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine At.write (g.body.site 1) 1 val ?_ ?_
  · have slot : readArg (packed 3 b) (.reg 2) = .ok v.n.toUInt64 := rfl
    have eq : v.n.toUInt64 = 0 ↔ v.n = 0 := by
      constructor
      · intro e; have ht := congrArg UInt64.toNat e; simpa [UInt64.toNat_ofNat_of_lt' v.toStore.fit] using ht
      · intro z; simp [z]
    have lit (k) : readArg (packed 3 b) (.lit k) = .ok k := rfl
    change runOp pol (packed 3 b) m (.select .eq 1 (.reg 2) (.lit 0) (.lit 1) (.lit 0)) = .ok ⟨true,packed 3 (b.put 1 val),m⟩
    by_cases h : v.n = 0 <;>
      simp [runOp,slot,lit,IR.Cmp.eval,eq,val,h,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  · exact At.finish (g.body.site 2) #[obj,word val] rfl ⟨rfl,rfl,rfl⟩

end IsEmpty

end Projection

end Into

end ViveProofs.Libraries.BTree
