-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetScan.Scan

/-! The shared iterator keeps a physical cursor and the live count
    of its suffix. Returning a key preserves the borrowed owner. -/
namespace Vive.Core.Reference.Library.SetScan
open Adapter Walk
namespace Caller
private def found (x : Request) := x.hit.2.isSome
private abbrev Input (b) := Sample found b
private def env (b : Bool) (x : Input b) := { Walk.env ⟨x.val,#[]⟩ with units:=x.val.hit.1 }
private abbrev world (b : Bool) := World.structured (env b)
private def token (start : Part) (remaining : Mark) : Walk.Slot := .object (.tuple [start,num remaining])
private def init := token (.word (.lit 0)) .count
private def current := token (num .slot) .left
private def advanced := token (num .stop) .after
private def out (b : Bool) : Walk.Slot := if b then view (.atom .output) else .vacant
private def pat (kind : Query) (b : Bool) : Pattern Mark Part :=
  let input := #[table,current,.vacant]
  match kind with
  | .seek => ⟨frame .slot .vacant,b,frame .stop (out b),0⟩
  | .iter => ⟨#[table,.vacant],true,#[table,init],0⟩
  | .remaining => ⟨input,true,#[table,current,reg .left],0⟩
  | .next => ⟨input,b,if b then #[table,advanced,out b] else input,0⟩
private theorem meaning (kind : Query) (b : Bool) (x : Input b) :
    (pat kind b).eval (world b x)=operation kind x.val := by
  have h : x.val.hit.2.isSome=b := x.property
  cases kind <;> try rfl
  all_goals cases b
  all_goals first
    | have miss : x.val.hit.2=none := by cases e:x.val.hit.2 <;> simp_all
      unfold operation spec;rw [miss];rfl
    | have hit : x.val.hit.2=some (x.val.hit.2.getD (.word 0)) := by cases e:x.val.hit.2 <;> simp_all
      unfold operation spec;rw [hit];rfl
private def useScan (b) (c : Implementation spec p q) :
    Summary (world b) p (entry (world b) q (frame .slot .vacant)) 0 :=
  ⟨b,frame .stop (out b),0,c.cost,false,fun x => by
    have h := c.executes x.val
    have eq : (pat .seek b).eval (world b x) = spec x.val := meaning .seek b x
    rw [←eq] at h
    exact h,by intro n;contradiction⟩
private def worker (b : Bool) (p : Checked) : Summarize (world b) p := fun q f m => do
  if h : f=frame .slot .vacant ∧ m=0 then
    let c ← scan? p q
    return h.1 ▸ h.2 ▸ useScan b c
  none
private def primitive (b : Bool) (op : Op) (s : Walk.Frame) (m : Nat) : Option (Adapter.Effect (world b) op s m) :=
  match op with
  | .slen n i =>
    if h : s.object? i=some (.ref (.atom .row)) then
      some ⟨true,s.set! n (reg .count),m,fun x => by
        let e := world b x
        have src : liveAt (e.slots s) i=.ok (.reference x.val.t.storage) := e.held h
        change runOp e.policy (e.slots s) (e.memory m) (.slen n i)=.ok ⟨true,e.slots (s.set! n (reg .count)),e.memory m⟩
        simp only [runOp,readIndexed,src,Table.storage,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | other => structured? (env b) other s m

private theorem done (x : Input b) : (x.val.remaining.toUInt64== 0) = !b := by
  have h : decide (x.val.remaining≠0)=b := x.val.present.symm.trans x.property
  cases b
  · have := of_decide_eq_false h
    simp [show x.val.remaining=0 by omega]
  · have nz := of_decide_eq_true h
    simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' x.val.left_fit,nz]
private theorem advance (x : Input true) : x.val.remaining.toUInt64 - 1 = x.val.advance.remaining.toUInt64 := by
  rw [x.val.step x.property]
  change UInt64.ofNat (x.val.advance.remaining+1) - 1 = UInt64.ofNat x.val.advance.remaining
  rw [UInt64.ofNat_add];simp

private def reader (p : Checked) (b : Bool) : Reader (world b) p where
  worker := worker b p
  primitive := primitive b
  compare op a v := match op,a,v with
    | .eq,.ref .left,.lit n => if h : n=0 then some ⟨!b,fun x => by subst n;exact done x⟩ else none
    | _,_,_ => none
  calculate op a v := match b,op,a,v with
    | true,.sub,.ref .left,.lit n => if h : n=1 then some ⟨.ref .after,fun x => by subst n;exact advance x⟩ else none
    | _,_,_,_ => none

def paths (kind : Query) (p : Checked) : Cases (operation kind) Bool Mark Part p :=
  ⟨[false,true],by decide,found,world,pat kind,meaning kind,reader p⟩
end Caller
def certify? (kind : Query) (p : Checked) (q : CheckedProc) : Option (Implementation (operation kind) p q) :=
  (Caller.paths kind p).certify? q
end Vive.Core.Reference.Library.SetScan
