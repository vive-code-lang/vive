-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Model
import Vive.Core.Reference.Library.SetProbe.Reader
import Vive.Core.Reference.Library.OwnerKey.Hash

/-! Follow the structural hash and the borrowed chain search.
    A match lends the resident, preserving its allocation identity. -/
namespace Vive.Core.Reference.Library.OwnerSet.Borrow
open Adapter
open OwnerKey (Key)

def spec (has : Bool) (x : Request) : Call :=
  let args := fun item => #[some (.reference x.table.owner),some x.key.view,item]
  let out := if has then word (if x.hit.isSome then 1 else 0) else x.hit.map Key.view
  ⟨args none,x.mem,x.policy,x.probe.work,has || x.hit.isSome,args out,x.mem⟩

private def compare? [DecidableEq Instr] (p : Checked) : SetProbe.Compare keys p := fun q => do
  let c ← OwnerKey.Equal.certify? q
  return ⟨⟨7,6⟩,fun x => by
    change Returns p _ (7+6*x.key.cells.size) _ _ _ _ _
    rw [Nat.add_comm 7]
    exact OwnerKey.Equal.Certificate.compares c.down x.item x.key 1⟩

inductive Mark where | mask | hash | top | free | pred | idx deriving DecidableEq
open SetProbe (Obj)
private abbrev Part := Payload Mark Obj
private abbrev Slot := Symbol Mark Part
private def ref (x : Obj) : Slot := .object (.ref (.atom x))
private def reg (x : Mark) : Slot := .word (.ref x)
private def found (x : Request) := x.index.isSome
private abbrev Input (b) := Sample found b
private def env (b : Bool) (x : Input b) : Env Mark Obj where
  scalar
    | .mask => WordSet.mask x.val.table.cap | .hash => x.val.key.hash
    | .top => x.val.table.top.toUInt64 | .free => x.val.table.dir.links WordSet.vacant
    | .pred => (SetProbe.begin_ x.val.probe).position | .idx => (x.val.index.getD 0).toUInt64
  object
    | .cells => x.val.table.row.storage | .meta => x.val.table.dir.owner
    | .key => x.val.key.owner | .item => (x.val.get (x.val.index.getD 0)).owner
  policy := x.val.policy
  memory _ := x.val.mem
  units := x.val.probe.work

private abbrev world b := World.structured (env b)
private theorem pick (x : Input b) : x.val.index=if b then some (x.val.index.getD 0) else none := by
  have h : x.val.index.isSome=b := x.property
  cases b <;> cases e : x.val.index <;> simp_all

private def frame (pred idx item : Slot) :=
  #[ref .cells,ref .meta,reg .mask,ref .key,reg .hash,pred,idx,item]
private def findIn := frame .vacant .vacant .vacant
private def findOut (b : Bool) :=
  frame (reg .pred) (if b then reg .idx else .vacant) (if b then ref .item else .vacant)
private theorem render (x : Input b) : (SetProbe.spec x.val.probe).out=(world b x).slots (findOut b) := by
  change SetProbe.args x.val.probe _ (SetProbe.argIndex x.val.index) (SetProbe.loan x.val.probe x.val.index)=_
  rw [pick x]
  cases b <;> rfl

private def calls [DecidableEq Instr] (b : Bool) (p : Checked) : Summarize (world b) p := fun q f m => do
  if h : f=#[ref .key,.word (.lit 0)] then
    let c ← OwnerKey.Hash.read? (some 0) p q
    return ⟨true,#[ref .key,reg .hash],m,c.cost,false,fun x => by
      rw [h]
      have when_ : x.val.key.cells.size ≤ x.val.probe.work := Nat.le_add_right ..
      exact (c.executes ⟨x.val.key,x.val.policy,x.val.mem⟩).extend (c.cost.mono when_),by intro h;contradiction⟩
  if h : f=findIn then
    let c ← SetProbe.certify? (compare? p) q
    return ⟨b,findOut b,m,c.cost,false,fun x => by
      have run_ := c.executes x.val.probe
      have ok : (SetProbe.spec x.val.probe).ok=b := x.property
      unfold Call.runs at run_
      rw [ok,render] at run_
      rw [h]
      exact run_,by intro h;contradiction⟩
  none

private def pat (has b : Bool) : Pattern Mark Part :=
  let view := Symbol.object (.ref (.tuple [.atom .cells,.atom .meta,.word (.ref .mask),.word (.ref .top),.word (.ref .free)]))
  let out := if has then .word (.lit (if b then 1 else 0)) else if b then ref .item else .vacant
  ⟨#[view,ref .key,.vacant],has || b,#[view,ref .key,out],0⟩
private theorem meaning (has b : Bool) (x : Input b) : (pat has b).eval (world b x)=spec has x.val := by
  unfold spec
  rw [←x.val.matching,pick x]
  cases has <;> cases b <;> rfl

def paths [DecidableEq Instr] (has : Bool) (p : Checked) : Cases (spec has) Bool Mark Part p :=
  ⟨[false,true],by decide,found,world,pat has,meaning has,fun b =>
    {worker:=calls b p,primitive:=structured? (env b)}⟩
def certify? [DecidableEq Instr] (has : Bool) (p : Checked) (q : CheckedProc) := (paths has p).certify? q
end Vive.Core.Reference.Library.OwnerSet.Borrow
