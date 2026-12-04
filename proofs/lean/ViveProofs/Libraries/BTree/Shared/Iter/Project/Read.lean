-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Project.Open
import ViveProofs.Libraries.BTree.Shared.Iter.Step

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace Project

namespace Step

def code (step : String) : List Instr :=
  [.step (.set 5 (.reg 2)) 1 1,
   .step (.unpack 1 [4]) 2 2,
   .step (.call step [] [0, 4, 5, 3] []) 3 5,
   .step (.pack 1 [4]) 4 4,
   .ret true,
   .step (.pack 1 [4]) 6 6,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 2 (Iter.Step.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 2 code 2 (Iter.Step.inspect p)

def args (v : Arena) (x : Interval) (s : Paths) (b : Bool) (val : Option Value) :=
  #[ref v.object,some (wrap (Iter.image v x s)),word (dir b),val]

theorem worker (g : Layout p q) (ok : Ready v x s) (b : Bool) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s b none)) m (useful x)
      (args v (x.next b) out b (pair v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  obtain ⟨_,out,run_,rest⟩ := Iter.Step.worker (m:=m) (pol:=pol) g.inner ok b
  let y := x.next b
  let u := Iter.image v y out
  let val := Range.pair v x b
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (args v x s b none)) m (useful x) (args v y out b val) m := by
    let init := ((Bank.empty.set 0 (ref v.object)).set 1 (some (wrap (Iter.image v x s)))).put 2 (dir b)
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=6) (s:=init) ?_ rfl
    refine At.write (g.body.site 0) 5 (dir b) rfl ?_
    refine Records.unpack (g.body.site 1) [Iter.image v x s] rfl ?_
    refine At.call g.target (g.body.site 2) (fun t => (t.set 4 (some u)).set 3 val) run_ rfl
      (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
    cases useful x
    · refine Records.pack (g.body.site 5) [u] rfl ?_
      exact At.finish (g.body.site 6) (args v y out b val) rfl ⟨rfl,rfl,rfl⟩
    · refine Records.pack (g.body.site 3) [u] rfl ?_
      exact At.finish (g.body.site 4) (args v y out b val) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,out,ran,rest⟩

end Step

namespace Reader

def code (value b : Bool) (step : String) : List Instr :=
  [.step (.set 4 (.lit (dir b))) 1 1,
   .step (.call step [] [0,1,4,3] []) 2 5,
   .step (.borrow 2 3 ⟨true,[if value then 1 else 0]⟩) 3 3,
   .step (.drop 3) 4 4,
   .ret true,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (value b : Bool) := Delegate p q (code value b) 2 (Project.Step.Layout p)
def inspect (p : Checked) (q : CheckedProc) (value b : Bool) : Option (Layout p q value b) :=
  delegate p q 1 (code value b) 2 (Project.Step.inspect p)

def item (value : Bool) (v : Arena) (i : Nat) := if value then v.value i else v.key i
def selected (value : Bool) (v : Arena) (x : Interval) (b : Bool) := (x.pick b).map fun i => Value.reference (item value v i)

theorem worker (g : Layout p q value b) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s none)) m (useful x)
      (args v (x.next b) out (selected value v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  obtain ⟨_,out,run_,rest⟩ := Project.Step.worker (m:=m) (pol:=pol) g.inner ok b
  let y := x.next b
  let u := wrap (Iter.image v y out)
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (args v x s none)) m (useful x) (args v y out (selected value v x b)) m := by
    let init := (Bank.empty.set 0 (ref v.object)).set 1 (some (wrap (Iter.image v x s)))
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=5) (s:=init) ?_ rfl
    refine At.write (g.body.site 0) 4 (dir b) rfl ?_
    refine At.call g.target (g.body.site 1) (fun t => (t.set 1 (some u)).set 3 (pair v x b)) run_ rfl
      (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
    by_cases live : x.live
    · simp only [useful,Range.pair,binding,selected,Interval.pick,live,decide_true,↓reduceIte,Option.map_some]
      let i := x.rank b
      refine At.borrow (g.body.site 2) (item value v i) (by cases value <;> rfl) ?_
      refine Resident.dropRef (g.body.site 3) (v.pair i) rfl ?_
      exact At.finish (g.body.site 4) (args v y out (ref (item value v i))) rfl ⟨rfl,rfl,rfl⟩
    · simp only [useful,Range.pair,binding,selected,Interval.pick,live,decide_false,Bool.false_eq_true,↓reduceIte,Option.map_none]
      exact At.finish (g.body.site 5) (args v y out none) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,out,ran,rest⟩

end Reader

end Project

end Iter

end Shared

end ViveProofs.Libraries.BTree
