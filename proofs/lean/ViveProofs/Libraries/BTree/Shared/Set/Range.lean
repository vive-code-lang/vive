-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Set.Read
import ViveProofs.Libraries.BTree.Shared.Set.Copy

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace SetRange

def name (op : Range.Method) := op.name.replace "btree_" "btree_set_"

def wrapper : Range.Method → (String → List Instr)
  | .front | .back => SetRead.code
  | .clone => SetCopy.code
  | op => Lift.code (op.index-1)

def callSite : Range.Method → Nat
  | .front | .back | .clone => 2
  | _ => 1

abbrev Layout (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) (op : Range.Method) :=
  Delegate p q (wrapper op) (callSite op+1) (fun f => op.Impl p f pr)

def inspect (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) (op : Range.Method) : Option (Layout p q pr op) :=
  delegate p q (callSite op) (wrapper op) (callSite op+1) (fun f => op.read p f pr)

def args (v : Arena) (input : Lift.Inputs) (x : Interval) (t : Option Paths) := input.args v.set ((result v x t).map wrap)
abbrev both (l h : Mark v) := Lift.Inputs.both l.needle l.strict h.needle h.strict
abbrev one (a : Mark v) := Lift.Inputs.one a.needle a.strict

private theorem some_ : (result v x t).isSome = t.isSome := by cases t <;> rfl

theorem all (g : Layout p q pr .all) (tree : Shape v z) :
    ∃ cost s mem, Returns p pol cost (Machine.frame q (args v .all (All.whole v) none)) m s.isSome (args v .all (All.whole v) s) mem ∧
      AcquiredBoth v (All.whole v) pol m (needed v z) s mem := by
  obtain ⟨_,s,_,run_,receipt⟩ := All.worker (m:=m) (pol:=pol) g.inner tree
  rw [←some_ (v:=v) (x:=All.whole v)] at run_
  obtain ⟨_,ran⟩ := Lift.lift (x:=.all) g.target g.body run_
  rw [some_] at ran
  exact ⟨_,s,_,ran,receipt⟩

abbrev side (b : Bool) := if b then Range.Method.upper else .lower

theorem single {v : Arena} (g : Layout p q v.projection (side b)) (a : Mark v)
    (tree : Shape v z) (cuts : Window (One.low a b) (One.high a b) x) :
    ∃ fuel s mem, Returns p pol fuel (Machine.frame q (args v (one a) x none)) m s.isSome (args v (one a) x s) mem ∧
      AcquiredBoth v x pol m (needed v z) s mem := by
  have layout : One.Layout p g.target.proc v.projection b := by cases b <;> exact g.inner
  have body : Body q (Lift.code 2 g.target.name) 2 := by cases b <;> exact g.body
  obtain ⟨_,s,_,run_,receipt⟩ := One.worker (m:=m) (pol:=pol) layout a tree cuts
  rw [←some_ (v:=v) (x:=x)] at run_
  obtain ⟨_,ran⟩ := Lift.lift (x:=one a) g.target body run_
  rw [some_] at ran
  exact ⟨_,s,_,ran,receipt⟩

theorem bound {v : Arena} {l h : Mark v} (g : Layout p q v.projection .full)
    (tree : Shape v z) (cuts : Window (some l) (some h) x) :
    ∃ cost s mem, Returns p pol cost (Machine.frame q (args v (both l h) x none)) m s.isSome (args v (both l h) x s) mem ∧
      Both.Receipt l h x pol m (needed v z) s mem := by
  obtain ⟨_,s,_,run_,receipt⟩ := Both.worker (pol:=pol) (m:=m) g.inner tree cuts
  rw [←some_ (v:=v) (x:=x)] at run_
  obtain ⟨_,ran⟩ := Lift.lift (x:=both l h) g.target g.body run_
  rw [some_] at ran
  exact ⟨_,s,_,ran,receipt⟩

def copyArgs (v : Arena) (x : Interval) (s : Paths) (out : Option Paths) := SetCopy.args v (image v x s) (result v x out)
theorem clone (g : Layout p q pr .clone) (ok : Ready v x s) :
    ∃ cost out mem, Returns p pol cost (Machine.frame q (copyArgs v x s none)) m out.isSome
      (copyArgs v x s out) mem ∧ Clone.Response v x s pol m out mem := by
  obtain ⟨_,out,_,run_,resp⟩ := Clone.worker (m:=m) (pol:=pol) g.inner ok
  rw [←some_ (v:=v) (x:=x)] at run_
  obtain ⟨_,ran⟩ := SetCopy.lift v g.target g.body run_
  rw [some_] at ran
  exact ⟨_,out,_,ran,resp⟩

abbrev end_ (b : Bool) := if b then Range.Method.back else .front
def readArgs (v : Arena) (x : Interval) (s : Paths) := SetRead.args v (image v x s)
abbrev item (v : Arena) (x : Interval) (b : Bool) := member v.toStore (x.pick b)

theorem next (g : Layout p q pr (end_ b)) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (readArgs v x s none)) m (useful x)
      (readArgs v (x.next b) out (item v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  have layout : Reader.Layout p g.target.proc b := by cases b <;> exact g.inner
  have body : Body q (SetRead.code g.target.name) 3 := by cases b <;> exact g.body
  obtain ⟨_,out,run_,rest⟩ := Reader.worker (pol:=pol) (m:=m) layout ok
  have pick : (x.pick b).isSome = useful x := by by_cases h : x.live <;> simp [useful,Interval.pick,h]
  rw [←pick] at run_
  obtain ⟨_,ran⟩ := SetRead.lift v g.target body run_
  rw [pick] at ran
  exact ⟨_,out,ran,rest⟩

end SetRange

end Shared

end ViveProofs.Libraries.BTree
