-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Set.Read
import ViveProofs.Libraries.BTree.Shared.Iter.Project.Read
import ViveProofs.Libraries.BTree.Shared.Iter.Project.Clone

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

inductive Form where | map | set | keys | values
  deriving DecidableEq

inductive Method where | new | count | clone | front | back
  deriving DecidableEq

def base : Form → String
  | .map => "btree_iter"
  | .set => "btree_set_iter"
  | .keys => "btree_keys"
  | .values => "btree_values"

def name (f : Form) (op : Method) :=
  let pre := if (f == .keys || f == .values) && (op == .count || op == .clone) then "btree_projection" else base f
  pre ++ match op with
    | .new => ""
    | .count => "_len"
    | .clone => "_try_clone"
    | .front => "_next"
    | .back => "_next_back"

def methods : List (Form × Method) :=
  [Form.map, .set, .keys, .values].flatMap fun f =>
    (if f == .values then [Method.new,.front,.back] else [Method.new,.count,.clone,.front,.back]).map (f,·)

/-- Projections and sets each wrap the shared iterator in one field. -/
def countCode (f : Form) : List Instr :=
  [.step (.scalar 2 (.project 1 ⟨false,if f = .map then [1] else [1,0]⟩)) 1 1,.ret true]

def Impl (p : Checked) (q : CheckedProc) (f : Form) (op : Method) : Type :=
  match op, f with
  | .count,f => PLift (Body q (countCode f) 0)
  | .new,.map => Create.Layout p q
  | .clone,.map => Copy.Layout p q
  | .front,.map => Reader.Layout p q false
  | .back,.map => Reader.Layout p q true
  | .new,.set => Set.Open.Layout p q
  | .clone,.set => Set.Clone.Layout p q
  | .front,.set => Set.Reader.Layout p q false
  | .back,.set => Set.Reader.Layout p q true
  | .new,.keys => Project.New.Layout p q
  | .clone,.keys => Project.Clone.Layout p q
  | .front,.keys => Project.Reader.Layout p q false false
  | .back,.keys => Project.Reader.Layout p q false true
  | .new,.values => Project.New.Layout p q
  | .clone,.values => Project.Clone.Layout p q
  | .front,.values => Project.Reader.Layout p q true false
  | .back,.values => Project.Reader.Layout p q true true

def inspect (p : Checked) (q : CheckedProc) : (f : Form) → (op : Method) → Option (Impl p q f op)
  | f,.count => body? q (countCode f) 0
  | .map,.new => Create.inspect p q
  | .map,.clone => Copy.inspect p q
  | .map,.front => Reader.inspect p q false
  | .map,.back => Reader.inspect p q true
  | .set,.new => Set.Open.inspect p q
  | .set,.clone => Set.Clone.inspect p q
  | .set,.front => Set.Reader.inspect p q false
  | .set,.back => Set.Reader.inspect p q true
  | .keys,.new => Project.New.inspect p q
  | .keys,.clone => Project.Clone.inspect p q
  | .keys,.front => Project.Reader.inspect p q false false
  | .keys,.back => Project.Reader.inspect p q false true
  | .values,.new => Project.New.inspect p q
  | .values,.clone => Project.Clone.inspect p q
  | .values,.front => Project.Reader.inspect p q true false
  | .values,.back => Project.Reader.inspect p q true true

def root (f : Form) (v : Arena) := if f = .set then v.set else v.object
def owned (f : Form) (v : Arena) (x : Interval) (s : Paths) := if f = .map then image v x s else wrap (image v x s)
def output (f : Form) (v : Arena) (x : Interval) (t : Option Paths) :=
  if f = .map then result v x t else (result v x t).map wrap
def element (f : Form) (v : Arena) (i : Nat) := match f with
  | .map => v.pair i
  | .keys | .set => v.key i
  | .values => v.value i
def pick (f : Form) (v : Arena) (x : Interval) (b : Bool) := (x.pick b).map fun i => Value.reference (element f v i)
def inputs (f : Form) (v : Arena) (s : Option Paths) := #[ref (root f v),output f v (All.whole v) s]
def values (f : Form) (v : Arena) (x : Interval) (s : Paths) (val : Option Value) := #[ref (root f v),some (owned f v x s),val]
def end_ (b : Bool) := if b then Method.back else .front

theorem create (g : Impl p q f .new) (tree : Shape v z) :
    ∃ cost s mem, Returns p pol cost (Machine.frame q (inputs f v none)) m s.isSome (inputs f v s) mem ∧
      AcquiredBoth v (All.whole v) pol m (needed v z) s mem := by
  cases f
  · exact Create.worker g tree
  · exact Set.Open.worker g tree
  · exact Project.New.worker g tree
  · exact Project.New.worker g tree

theorem count (g : Impl p q f .count) (v : Arena) (x : Interval) (s : Paths) :
    ∃ cost, Returns p pol cost (Machine.frame q (values f v x s none)) m true (values f v x s (reg x.length)) m := by
  have body : Body q (countCode f) 0 := g.down
  apply Produces.returns
  let start := (Bank.empty.set 0 (ref (root f v))).set 1 (some (owned f v x s))
  refine Produces.start body (n:=3) (s:=start) ?_ rfl
  refine At.write (body.site 0) 2 x.length.toUInt64 ?_ ?_
  · cases f <;> rfl
  exact At.finish (body.site 1) (values f v x s (reg x.length)) rfl ⟨rfl,rfl,rfl⟩

theorem clone (g : Impl p q f .clone) (ready : Ready v x s) :
    ∃ cost t mem, Returns p pol cost (Machine.frame q (values f v x s none)) m t.isSome
      (values f v x s (output f v x t)) mem ∧ Range.Clone.Response v x s pol m t mem := by
  cases f
  · exact Copy.worker g ready
  · exact Set.Clone.worker g ready
  · exact Project.Clone.worker g ready
  · exact Project.Clone.worker g ready

theorem next (g : Impl p q f (end_ b)) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (values f v x s none)) m (useful x)
      (values f v (x.next b) out (pick f v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  cases f <;> cases b
  · exact Reader.worker g ok
  · exact Reader.worker g ok
  · exact Set.Reader.worker g ok
  · exact Set.Reader.worker g ok
  · exact Project.Reader.worker g ok
  · exact Project.Reader.worker g ok
  · exact Project.Reader.worker g ok
  · exact Project.Reader.worker g ok

end Iter

end Shared

end ViveProofs.Libraries.BTree
