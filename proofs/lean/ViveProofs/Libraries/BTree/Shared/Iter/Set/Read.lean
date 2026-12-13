-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Set.Open
import ViveProofs.Libraries.BTree.Shared.Iter.Reader

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace Set

namespace Step

def code (front front_back : String) : List Instr :=
  [.step (.borrow 6 0 ⟨true,[0]⟩) 1 1,
   .step (.unpack 1 [4]) 2 2,
   .step (.cmp .eq (.reg 2) (.lit 0)) 3 4,
   .step (.call front [] [6, 4, 5] []) 5 8,
   .step (.call front_back [] [6, 4, 5] []) 5 8,
   .step (.borrow 3 5 ⟨true,[0]⟩) 10 10,
   .step (.pack 1 [4]) 11 11,
   .ret true,
   .step (.pack 1 [4]) 12 12,
   .ret false,
   .step (.endLoans [5]) 6 6,
   .step (.endLoans [6]) 7 7,
   .step (.endLoans [6]) 9 9]

structure Layout (p : Checked) (q : CheckedProc) where
  pick : Bool → Target p
  body : Body q (code (pick false).name (pick true).name) 3
  inner : ∀ b, Iter.Reader.Layout p (pick b).proc b

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 3
  let b ← target p q 4
  let u ← Iter.Reader.inspect p a.proc false
  let v ← Iter.Reader.inspect p b.proc true
  return ⟨(fun k => if k then b else a),(← body? q (code a.name b.name) 3).down,fun k => match k with
    | true => v
    | false => u⟩

def args (v : Arena) (x : Interval) (s : Paths) (b : Bool) (val : Option Value) :=
  #[loan v,some (wrap (Iter.image v x s)),word (dir b),val]
def item (v : Arena) (x : Interval) (b : Bool) := member v.toStore (x.pick b)

theorem worker (g : Layout p q) (ok : Ready v x s) (b : Bool) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s b none)) m (useful x)
      (args v (x.next b) out b (item v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  obtain ⟨_,out,run_,rest⟩ := Iter.Reader.worker (m:=m) (pol:=pol) (g.inner b) ok
  let y := x.next b
  let u := Iter.image v y out
  have site : q.code[if !b then 3 else 4]? = some (.step (.call (g.pick b).name [] [6,4,5] []) 5 8) := by
    cases b <;> first | exact g.body.site 3 | exact g.body.site 4
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (args v x s b none)) m (useful x) (args v y out b (item v x b)) m := by
    let init := ((Bank.empty.set 0 (loan v)).set 1 (some (wrap (Iter.image v x s)))).put 2 (dir b)
    apply Produces.returns
    refine Produces.start g.body (n:=7) (s:=init) ?_ rfl
    refine At.borrow (g.body.site 0) v.object rfl ?_
    refine Records.unpack (g.body.site 1) [Iter.image v x s] rfl ?_
    refine At.advance (g.body.site 2) (ok:=!b) (t:=Records.scatter (init.set 6 (ref v.object)) 1 [4] [Iter.image v x s])
      (after:=m) (by cases b <;> rfl) ?_
    refine At.call (g.pick b) site (fun t => (t.set 4 (some u)).set 5 (pair v x b)) run_ rfl
      (restore_pair rfl) ?_
    by_cases live : x.live
    · simp only [useful,Range.pair,binding,item,member,Interval.pick,live,decide_true,↓reduceIte,Option.map_some]
      let val := v.key (x.rank b)
      refine At.borrow (g.body.site 5) val rfl ?_
      refine At.clear (g.body.site 10) 5 rfl ?_
      refine Records.pack (g.body.site 6) [u] rfl ?_
      refine At.clear (g.body.site 11) 6 rfl ?_
      exact At.finish (g.body.site 7) (args v y out b (ref val)) rfl ⟨rfl,rfl,rfl⟩
    · simp only [useful,Range.pair,binding,item,member,Interval.pick,live,decide_false,Bool.false_eq_true,↓reduceIte,Option.map_none]
      refine Records.pack (g.body.site 8) [u] rfl ?_
      refine At.clear (g.body.site 12) 6 rfl ?_
      exact At.finish (g.body.site 9) (args v y out b none) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,ran⟩ := proof
  exact ⟨cost,out,ran,rest⟩

end Step

namespace Reader

abbrev Layout (p : Checked) (q : CheckedProc) (b : Bool) := BindEnd.Layout p q b (Set.Step.Layout p)
def inspect (p : Checked) (q : CheckedProc) (b : Bool) : Option (Layout p q b) := BindEnd.inspect p q b (Set.Step.inspect p)

theorem worker (g : Layout p q b) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (Set.args v x s none)) m (useful x)
      (Set.args v (x.next b) out (Set.Step.item v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  obtain ⟨_,out,run_,rest⟩ := Set.Step.worker (m:=m) (pol:=pol) g.inner ok b
  obtain ⟨_,ran⟩ := BindEnd.lift g run_
  exact ⟨_,out,ran,rest⟩

end Reader

end Set

end Iter

end Shared

end ViveProofs.Libraries.BTree
