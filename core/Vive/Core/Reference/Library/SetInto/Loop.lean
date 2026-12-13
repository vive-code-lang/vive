-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetInto.Walk

namespace Vive.Core.Reference.Library.SetInto.Walk
open Adapter
private def transfer (k : Phase) (f : Frame) (m j i a)
    (s : f.object? i=some (.atom .row)) (addr : f.number? a=some (.ref .index)) :
    Option (Adapter.Effect (world k) (.stake i a j) f m) := match k with
  | .found => some ⟨true,(f.set! i (obj .after)).set! j (obj .key),m,fun x => by
    let e := world .found x
    have src : liveAt (e.slots f) i=.ok x.val.row := e.held s
    have idx : readArg (e.slots f) a=.ok (x.val.past+x.val.offset).toUInt64 := e.arg addr
    rw [x.property.2] at idx
    dsimp only;rw [x.val.take x.property.1 src idx,Env.put,Env.put];rfl⟩
  | .hole => some ⟨false,f,m,fun x => by
    let e := world .hole x
    have src : liveAt (e.slots f) i=.ok x.val.row := e.held s
    have idx : readArg (e.slots f) a=.ok (x.val.past+x.val.offset).toUInt64 := e.arg addr
    exact x.val.skip x.property.1 x.property.2 src idx⟩
  | .enter _ => none
private def primitive (k : Phase) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (world k) op f m) :=
  match op with
  | .slen n i =>
    if h : f.object? i=some (.atom .row) then
      some ⟨true,f.set! n (reg .len),m,fun x => by
        have src : liveAt ((world k x).slots f) i=.ok x.val.row := (world k x).held h
        simp only [runOp,readIndexed,src,Request.row,Sparse.entry,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .stake i a j =>
    if h : f.object? i=some (.atom .row) ∧ f.number? a=some (.ref .index)
      then transfer k f m j i a h.1 h.2 else none
  | other => structured? (fun x : Input k => env x.val) other f m
private def reader (p : Checked) (k : Phase) : Reader (world k) p where
  primitive := primitive k
  compare op a b := match k,op,a,b with
    | .enter live,.eq,.ref .len,.lit n =>
      if h : n=0 then some ⟨!live,fun x => by subst n;exact x.val.exhaustion.trans (congrArg Bool.not x.property.1)⟩ else none
    | _,_,_,_ => none
  calculate op a b := match op,a,b with
    | .add,.ref .index,.lit n => if h : n=1 then some ⟨.ref .next,fun _ => by
        subst n;exact (UInt64.ofNat_add ..).symm⟩ else none
    | _,_,_ => none

private def checker (p : Checked) : Flow.Flexible scheme p := ⟨phases,covers,reader p,sound⟩
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem run (c : Flow.Proof scheme.invariant p q) (vac : VacantLocals q 4) (x : Request) :
    (spec .next x).runs p q ((price c.rate).bound x.units) := by
  have h:=c.runs (entered x)
  have le : c.rate*scheme.invariant.potential (entered x) ≤ (price c.rate).bound x.units := by
    change c.rate*(x.units+2) ≤ c.rate*2+c.rate*x.units
    rw [Nat.mul_add];omega
  unfold Call.runs;rw [Machine.frame,entry_vacant_locals vac];exact h.extend le

def certify? (p : Checked) (q : CheckedProc) : Option (Implementation (spec .next) p q) := do
  if vac : VacantLocals q 4 then
    let c ← (checker p).certify? q
    return ⟨price c.rate,run c vac⟩
  none
end Vive.Core.Reference.Library.SetInto.Walk
