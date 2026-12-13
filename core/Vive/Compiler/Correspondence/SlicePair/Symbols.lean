-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Model

/-! Symbolic positions for the generated adapters. The input and
    arbitrary handler reply carry separate state columns. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference Library

inductive Axis where
  | base | count | size | lowA | highA | lowB | highB
  | plus (lhs rhs : Axis)
  | minus (lhs rhs : Axis)
  deriving DecidableEq

def Axis.value (x : Input) : Axis → UInt64
  | .base => x.child.first | .count => x.child.count | .size => x.cells.size.toUInt64
  | .lowA => x.a | .highA => x.b | .lowB => x.c | .highB => x.d
  | .plus a b => value x a + value x b
  | .minus a b => value x a - value x b

abbrev Number := Adapter.Number Axis
abbrev Cell := Adapter.Symbol Axis Unit
abbrev Template := Adapter.Template Axis Unit

def Kind.params : Kind → List Axis
  | .split => [.lowA]
  | .window => [.lowA,.highA]
  | .windowChild => [.base,.count,.lowA,.highA]
  | .splitChild => [.base,.count,.lowA]
  | .ranges => [.lowA,.highA,.lowB,.highB]
  | .rangesChild => [.base,.count,.lowA,.highA,.lowB,.highB]

def Kind.send : Kind → List Number
  | .window => [.ref .lowA,.ref .highA]
  | .windowChild => [.ref (.plus .base .lowA),.ref .highA]
  | .split => [.lit 0,.ref .lowA,.ref .lowA,.ref (.minus .size .lowA)]
  | .splitChild => [.ref .base,.ref .lowA,.ref (.plus .base .lowA),.ref (.minus .count .lowA)]
  | .ranges => [.lit 0,.ref .size,.ref .lowA,.ref .highA,.ref .lowB,.ref .highB]
  | .rangesChild => [.ref (.plus .base .lowA),.ref (.minus .highA .lowA),.ref (.plus .base .lowB),.ref (.minus .highB .lowB)]

def Input.send (x : Input) (k : Kind) := if k = .ranges then x.direct.header .rangesChild else x.coordinates k
def Input.dispatch (x : Input) (k : Kind) := frame (some x.owner) (x.send k) x.state

theorem Input.dispatch_invoke (x : Input) (k : Kind) (local_ : k ≠ .ranges) :
    x.dispatch k n = x.invoke k n := by simp [dispatch,invoke,send,local_]

theorem Input.dispatch_child (x : Input) : x.dispatch .ranges n = x.direct.args .rangesChild n := rfl

structure Answer where
  owner : Option Reference.Value
  state : Fields

def Answer.reply (y : Answer) (x : Input) (k : Kind) := frame y.owner (x.send k) y.state
def Answer.out (y : Answer) (x : Input) (k : Kind) := frame y.owner (x.header k) y.state

def row (head : List Number) (n : Nat) (replied : Bool) : Template :=
  let root : Cell := if replied then .saved (n+n) else .object ()
  let offset := if replied then n else 0
  (root :: head.map (fun a => (.word a : Cell)) ++ (List.range n).map fun i => (.saved (offset+i) : Cell)).toArray

def Kind.row (k : Kind) (n : Nat) := SlicePair.row (k.params.map (fun a => (.ref a : Number))) n
def Kind.call (k : Kind) (n : Nat) := SlicePair.row k.send n

structure Given where
  x : Input
  y : Answer

def Given.field (u : Given) (n i : Nat) := if i = n+n then u.y.owner else if i < n then u.x.state i else u.y.state (i-n)

def world (n : Nat) : Adapter.World Given Axis Unit := fun u => {
  object := fun _ => u.x.owner
  scalar := Axis.value u.x
  saved := ((List.range (n+n+1)).map (u.field n)).toArray
  policy := u.x.policy
  memory := fun _ => u.x.mem }

private theorem saved (u : Given) (i : Nat) (bound : i < n+n+1) : (world n u).value (.saved i) = u.field n i := by
  simp [world,Adapter.Env.value,getElem!_pos,bound]

private theorem before (u : Given) (i : Nat) (bound : i < n) : (world n u).value (.saved (0+i)) = u.x.state i := by
  rw [Nat.zero_add,saved _ _ (by omega),Given.field,if_neg (by omega),if_pos bound]

private theorem after (u : Given) (i : Nat) (bound : i < n) : (world n u).value (.saved (n+i)) = u.y.state i := by
  rw [saved _ _ (by omega),Given.field,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

private theorem payload (u : Given) : (world n u).value (.saved (n+n)) = u.y.owner := by
  rw [saved _ _ (by omega),Given.field,if_pos rfl]

private theorem assembled (u : Given) (head : List Number) (tail_ : Bool) :
    (world n u).slots (row head n tail_) =
      frame (if tail_ then u.y.owner else some u.x.owner) (head.map (world n u).number)
        (if tail_ then u.y.state else u.x.state) n := by
  have words : (fun a => (world n u).value (.word a)) = (fun a => some (Reference.Value.word ((world n u).number a))) := rfl
  have start : (List.range n).map (fun i => (world n u).value (.saved (0+i))) = (List.range n).map u.x.state :=
    List.map_congr_left fun i m => before u i (List.mem_range.mp m)
  have end_ : (List.range n).map (fun i => (world n u).value (.saved (n+i))) = (List.range n).map u.y.state :=
    List.map_congr_left fun i m => after u i (List.mem_range.mp m)
  simp only [Nat.zero_add] at start
  cases tail_ <;> simp [Adapter.Env.slots,row,frame,List.map_map,Function.comp_def,start,end_,payload,words] <;> rfl

private theorem headers (u : Given) (k : Kind) :
    (k.params.map (fun a => (.ref a : Number))).map (world n u).number = u.x.header k := by cases k <;> rfl

private theorem parameters (u : Given) (k : Kind) : k.send.map (world n u).number = u.x.send k := by
  cases k <;> try rfl
  all_goals simp [Kind.send,Input.send,Input.coordinates,Input.windows,Input.parent,Input.request,Kind.child,Kind.splitAt,Kind.single,Request.windows,
    Pair.args,world,Adapter.Env.number,Axis.value]

theorem Given.input (u : Given) : (world n u).slots (k.row n false) = u.x.args k n := by
  rw [Kind.row,assembled,headers]; rfl

theorem Given.dispatch (u : Given) : (world n u).slots (k.call n false) = u.x.dispatch k n := by
  rw [Kind.call,assembled,parameters]; rfl

theorem Given.reply (u : Given) : (world n u).slots (k.call n true) = u.y.reply u.x k n := by
  rw [Kind.call,assembled,parameters]; rfl

theorem Given.out (u : Given) : (world n u).slots (k.row n true) = u.y.out u.x k n := by
  rw [Kind.row,assembled,headers]; rfl

end Vive.Compiler.Correspondence.SlicePair
