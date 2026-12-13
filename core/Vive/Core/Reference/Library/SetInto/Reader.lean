-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetInto.Loop

namespace Vive.Core.Reference.Library.SetInto
open Adapter
private abbrev Input (b) := Sample Request.live b
private def env (b : Bool) (x : Input b) := {values x.val 0 #[] with units:=x.val.units}
private abbrev world b := World.structured (env b)
private def pat (kind : Query) (b : Bool) : Pattern Mark Part :=
  let open_ (v : Part) (m) : Pattern Mark Part := ⟨#[owner,.vacant],true,#[.vacant,.object v],m⟩
  let advance (before after_ : Part) : Pattern Mark Part :=
    let input := frame before .vacant
    ⟨input,b,if b then frame after_ (obj .key) else input,0⟩
  let length (t : Part) : Pattern Mark Part := ⟨frame (.ref t) .vacant,true,frame (.ref t) (reg .len),0⟩
  let holder := drain current .initial
  match kind with
  | .start => open_ fresh 1
  | .drain => open_ (drain fresh .len) 0
  | .next => advance current advanced
  | .drainNext => advance holder (drain advanced .initial)
  | .len => length current
  | .drainLen => length holder
  | .empty =>
    let input := #[.object current]
    ⟨input,!b,if b then input else #[.vacant],if b then 0 else 2⟩
private theorem meaning (kind : Query) (b : Bool) (x : Input b) :
    (pat kind b).eval (world b x)=spec kind x.val := by
  have h : x.val.live=b := x.property
  cases kind <;> try rfl
  all_goals cases b <;> simp only [spec,h] <;> rfl

private def useTake (b) (c : Implementation (spec .next) p q) :
    Summary (world b) p (entry (world b) q (frame current .vacant)) 0 :=
  ⟨b,(pat .next b).out,0,c.cost,false,fun x => by
    have h := c.executes x.val
    rw [←meaning .next b x] at h;exact h,by intro n;contradiction⟩
private def worker (b : Bool) (p : Checked) : Summarize (world b) p := fun q f m => do
  if h : f=frame current .vacant ∧ m=0 then
    let c ← Walk.certify? p q
    return h.1 ▸ h.2 ▸ useTake b c
  none
private def close (b : Bool) (f : Frame) (i) (h : f.object? i=some (.atom .row)) :
    Adapter.Effect (world b) (.releaseEmpty i) f 0 := match b with
  | true => ⟨false,f,0,fun x => by
    have nz : Sparse.count x.val.rest≠0 := of_decide_eq_true (x.val.present.symm.trans x.property)
    have src : liveAt ((world true x).slots f) i=.ok x.val.row := (world true x).held h
    simp [runOp,src,Request.row,Sparse.entry,nz,bind,Except.bind,pure,Except.pure]⟩
  | false => ⟨true,f.set! i .vacant,2,fun x => by
    have z : Sparse.count x.val.rest=0 := x.val.vacant x.property
    have src : liveAt ((world false x).slots f) i=.ok x.val.row := (world false x).held h
    simp only [runOp,src,Request.row,Sparse.entry,z,Sparse.size,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
private def primitive (b : Bool) (op : Op) (s : Frame) (m : Nat) : Option (Adapter.Effect (world b) op s m) :=
  match op with
  | .drop i =>
    if h : s.object? i=some (.atom .dir) ∧ m=0 then
      some ⟨true,s.set! i .vacant,1,fun x => by
        have src : liveAt ((world b x).slots s) i=.ok x.val.dir := (world b x).held h.1
        simp only [runOp,src,h.2,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else structured? (env b) (.drop i) s m
  | .slen n i =>
    if h : s.object? i=some (.atom .full) ∨ s.object? i=some (.ref (.atom .row)) then
      some ⟨true,s.set! n (reg .len),m,fun x => by
        rcases h with full | read
        · have src : liveAt ((world b x).slots s) i=.ok (Sparse.entry 0 x.val.rest) := (world b x).held full
          simp only [runOp,readIndexed,src,Sparse.entry,Env.put,bind,Except.bind,pure,Except.pure];rfl
        · have src : liveAt ((world b x).slots s) i=.ok (.reference x.val.row) := (world b x).held read
          simp only [runOp,readIndexed,src,Request.row,Sparse.entry,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .releaseEmpty i => if h : s.object? i=some (.atom .row) ∧ m=0 then some (h.2 ▸ close b s i h.1) else none
  | other => structured? (env b) other s m

def paths (kind : Query) (p : Checked) : Cases (spec kind) Bool Mark Part p :=
  ⟨[false,true],by decide,Request.live,world,pat kind,meaning kind,fun b => {worker:=worker b p,primitive:=primitive b}⟩
def certify? (kind : Query) (p : Checked) (q : CheckedProc) := (paths kind p).certify? q
end Vive.Core.Reference.Library.SetInto
