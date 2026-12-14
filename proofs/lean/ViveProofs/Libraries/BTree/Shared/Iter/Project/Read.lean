-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Project.Open
import ViveProofs.Libraries.BTree.Shared.Iter.Reader

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace Project

namespace Reader

def code (value : Bool) (step : String) : List Instr :=
  [.step (.unpack 1 [4]) 1 1,
   .step (.call step [] [0, 4, 3] []) 2 5,
   .step (.borrow 2 3 ⟨true,[if value then 1 else 0]⟩) 7 7,
   .step (.pack 1 [4]) 4 4,
   .ret true,
   .step (.pack 1 [4]) 6 6,
   .ret false,
   .step (.endLoans [3]) 3 3]

abbrev Layout (p : Checked) (q : CheckedProc) (value b : Bool) :=
  Delegate p q (code value) 2 (fun inner => Iter.Reader.Layout p inner b)

def inspect (p : Checked) (q : CheckedProc) (value b : Bool) : Option (Layout p q value b) :=
  delegate p q 1 (code value) 2 (fun inner => Iter.Reader.inspect p inner b)

def item (value : Bool) (v : Arena) (i : Nat) := if value then v.value i else v.key i
def selected (value : Bool) (v : Arena) (x : Interval) (b : Bool) := (x.pick b).map fun i => Value.reference (item value v i)

theorem worker (g : Layout p q value b) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s none)) m (useful x)
      (args v (x.next b) out (selected value v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  obtain ⟨_,out,run_,rest⟩ := Iter.Reader.worker (m:=m) (pol:=pol) g.inner ok
  let y := x.next b
  let u := Iter.image v y out
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (args v x s none)) m (useful x) (args v y out (selected value v x b)) m := by
    let init := (Bank.empty.set 0 (ref v.object)).set 1 (some (wrap (Iter.image v x s)))
    apply Produces.returns
    refine Produces.start g.body (n:=5) (s:=init) ?_ rfl
    refine Records.unpack (g.body.site 0) [Iter.image v x s] rfl ?_
    refine At.call g.target (g.body.site 1) (fun t => (t.set 4 (some u)).set 3 (pair v x b)) run_ rfl
      (restore_pair rfl) ?_
    by_cases live : x.live
    · simp only [useful,Range.pair,binding,selected,Interval.pick,live,decide_true,↓reduceIte,Option.map_some]
      let i := x.rank b
      refine At.borrow (g.body.site 2) (item value v i) (by cases value <;> rfl) ?_
      refine At.clear (g.body.site 7) 3 rfl ?_
      refine Records.pack (g.body.site 3) [u] rfl ?_
      exact At.finish (g.body.site 4) (args v y out (ref (item value v i))) rfl ⟨rfl,rfl,rfl⟩
    · simp only [useful,Range.pair,binding,selected,Interval.pick,live,decide_false,Bool.false_eq_true,↓reduceIte,Option.map_none]
      refine Records.pack (g.body.site 5) [u] rfl ?_
      exact At.finish (g.body.site 6) (args v y out none) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,out,ran,rest⟩

end Reader

end Project

end Iter

end Shared

end ViveProofs.Libraries.BTree
