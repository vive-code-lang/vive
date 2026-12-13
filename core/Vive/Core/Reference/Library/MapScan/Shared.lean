-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Loop

/-! A projection selects either or both fields of the same resident. -/
namespace Vive.Core.Reference.Library.MapScan
open Adapter
inductive Query where | new | len | clone | bucket | pair | key | value deriving DecidableEq
def Request.shared (kind : Query) (x : Request) : Call :=
  let src := some (Value.reference x.t.owner)
  let input := #[src,some x.token,none]
  let return_ (args : Slots) (ok : Bool) (out : Slots) : Call := ⟨args,x.mem,x.policy,x.groups x.group,ok,out,x.mem⟩
  let after := some (if x.hit.isSome then x.advance.token else x.token)
  let key := x.hit.map (fun k => Value.reference k.key)
  let value := x.hit.map (fun k => Value.reference k.value)
  match kind with
  | .new => return_ #[src,none] true #[src,some ({x with start:=0}:Request).token]
  | .len => return_ input true #[src,some x.token,some (.word x.remaining.toUInt64)]
  | .clone => return_ input true #[src,some x.token,some x.token]
  | .bucket => x.lendBucket
  | .pair => return_ #[src,some x.token,none,none] x.hit.isSome #[src,after,key,value]
  | .key => return_ input x.hit.isSome #[src,after,key]
  | .value => return_ input x.hit.isSome #[src,after,value]

namespace Shared
private def live (x : Request) := x.hit.isSome
private abbrev Input (b) := Sample live b
private def env (b : Bool) (x : Input b) :=
  {values x.val x.val.group #[] with units:=x.val.groups x.val.group}
private abbrev world (b : Bool) := World.structured (env b)
private def initial : Slot := .object (.tuple [.word (.lit 0),.word (.lit 0),num .len])
private def pat (kind : Query) (b : Bool) : Pattern Mark Part :=
  let input := frame current .vacant
  let next := if b then advanced else current
  let loan (v : Slot) := if b then v else .vacant
  let key := loan (view (.atom .key))
  let value := loan (view (.atom .value))
  match kind with
  | .new => ⟨#[table,.vacant],true,#[table,initial],0⟩
  | .len => ⟨input,true,frame current (reg .left),0⟩
  | .clone => ⟨input,true,frame current current,0⟩
  | .bucket => ⟨input,b,frame next (loan bucket),0⟩
  | .pair => ⟨#[table,current,.vacant,.vacant],b,#[table,next,key,value],0⟩
  | .key => ⟨input,b,frame next key,0⟩
  | .value => ⟨input,b,frame next value,0⟩
private theorem created (x : Request) : ({x with start:=0}:Request).token =
    .record [.word 0,.word 0,.word x.t.len.toUInt64] := by
  simp [Request.token,Request.group,Request.bits,Request.remaining,Request.items,Table.items,Table.len]
private theorem meaning (kind : Query) (b : Bool) (x : Input b) :
    (pat kind b).eval (world b x)=Request.shared kind x.val := by
  have h : x.val.hit.isSome=b := x.property
  cases kind <;> try rfl
  case new => simp only [Request.shared,created];rfl
  all_goals cases b
  all_goals first
    | have empty : x.val.hit=none := by cases e:x.val.hit <;> simp_all
      simp only [Request.shared,Request.lendBucket,Request.read,empty];rfl
    | have hit : x.val.hit=some x.val.pair := x.val.entry h
      simp only [Request.shared,Request.lendBucket,Request.read,hit];rfl

private def useBucket (b) (c : Implementation Request.lendBucket p q) :
    Summary (world b) p (entry (world b) q (frame current .vacant)) 0 :=
  ⟨b,(pat .bucket b).out,0,c.cost,false,fun x => by
    have h := c.executes x.val
    have eq : (pat .bucket b).eval (world b x)=x.val.lendBucket := meaning .bucket b x
    rw [←eq] at h;exact h,by intro n;contradiction⟩
private def worker (b : Bool) (p : Checked) : Summarize (world b) p := fun q f m => do
  if h : f=frame current .vacant ∧ m=0 then
    let c ← Walk.certify? p q
    return h.1 ▸ h.2 ▸ useBucket b c
  none
private def primitive (b : Bool) (op : Op) (s : Frame) (m : Nat) : Option (Adapter.Effect (world b) op s m) :=
  match op with
  | .slen n i =>
    if h : s.object? i=some (.ref (.atom .row)) then
      some ⟨true,s.set! n (reg .len),m,fun x => by
        let e := world b x
        have src : liveAt (e.slots s) i=.ok (.reference x.val.t.row) := e.held h
        change runOp e.policy (e.slots s) (e.memory m) (.slen n i)=.ok ⟨true,e.slots (s.set! n (reg .len)),e.memory m⟩
        simp only [runOp,readIndexed,src,Table.row,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | other => structured? (env b) other s m

def paths (kind : Query) (p : Checked) : Cases (Request.shared kind) Bool Mark Part p :=
  ⟨[false,true],by decide,live,world,pat kind,meaning kind,fun b => {worker:=worker b p,primitive:=primitive b}⟩
def certify? (kind : Query) (p : Checked) (q : CheckedProc) :=
  (paths kind p).certify? q
end Shared
end Vive.Core.Reference.Library.MapScan
