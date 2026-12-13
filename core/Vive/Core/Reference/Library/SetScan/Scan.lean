-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetScan.Walk

namespace Vive.Core.Reference.Library.SetScan.Walk
open Adapter
private theorem stored (x : Cursor) (h : x.at_<x.t.top) :
    x.t.backing[x.start.toNat]?.join=x.head := by
  unfold Table.backing Cursor.head
  simp only [Request.at_] at *
  rw [List.getElem?_toArray,List.getElem?_append_left h]

private def access (k : Phase) (f : Frame) (m j i a)
    (s : f.object? i=some (.ref (.atom .row))) (addr : f.number? a=some (.ref .slot)) :
    Option (Adapter.Effect (world k) (.borrowCell j i a) f m) := match k with
  | .key => some ⟨true,f.set! j key,m,fun x => by
    let e := world .key x
    have src : liveAt (e.slots f) i=.ok (.reference x.val.t.storage) := e.held s
    have idx : readArg (e.slots f) a=.ok x.val.start := e.arg addr
    have data := stored x.val x.property.1
    rw [x.property.2] at data
    change runOp e.policy (e.slots f) (e.memory m) (.borrowCell j i a)=.ok ⟨true,e.slots (f.set! j key),e.memory m⟩
    simp only [runOp,src,Table.storage,idx,data,bind,Except.bind,pure,Except.pure,Env.put]; rfl⟩
  | .hole => some ⟨false,f,m,fun x => by
    let e := world .hole x
    have src : liveAt (e.slots f) i=.ok (.reference x.val.t.storage) := e.held s
    have idx : readArg (e.slots f) a=.ok x.val.start := e.arg addr
    have data := stored x.val x.property.1
    rw [x.property.2] at data
    change runOp e.policy (e.slots f) (e.memory m) (.borrowCell j i a)=.ok ⟨false,e.slots f,e.memory m⟩
    simp only [runOp,src,Table.storage,idx,data,bind,Except.bind,pure,Except.pure]⟩
  | _ => none
private def primitive (k : Phase) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (world k) op f m) :=
  match op with
  | .borrowCell j i a =>
    if h : f.object? i=some (.ref (.atom .row)) ∧ f.number? a=some (.ref .slot)
      then access k f m j i a h.1 h.2 else none
  | other => structured? (fun x : Input k => env x.val) other f m

private theorem lt (x : Cursor) :
    IR.Cmp.lt.eval x.start x.t.top.toUInt64 = decide (x.at_<x.t.top) := by
  simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (top_fit x.toRequest),Request.at_]
private def reader (p : Checked) (k : Phase) : Reader (world k) p where
  primitive := primitive k
  compare op a b := match k,op,a,b with
    | .done,.lt,.ref .slot,.ref .top => some ⟨false,fun x => (lt x.val).trans (decide_eq_false x.property)⟩
    | .hole,.lt,.ref .slot,.ref .top => some ⟨true,fun x => (lt x.val).trans (decide_eq_true x.property.1)⟩
    | .key,.lt,.ref .slot,.ref .top => some ⟨true,fun x => (lt x.val).trans (decide_eq_true x.property.1)⟩
    | _,_,_,_ => none
  calculate op a b := match op,a,b with
    | .add,.ref .slot,.lit n => if h : n=1 then some ⟨.ref .next,fun x => by
        subst n; change x.val.start+1=UInt64.ofNat (x.val.start.toNat+1)
        rw [UInt64.ofNat_add,UInt64.ofNat_toNat];rfl⟩ else none
    | _,_,_ => none

private def checker (p : Checked) : Flow.Flexible scheme p := ⟨phases,covers,reader p,sound⟩
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem run (c : Flow.Proof scheme.invariant p q) (vac : VacantLocals q 3) (v : Request) :
    (spec v).runs p q ((price c.rate).bound v.hit.1) := by
  have h := c.runs (entered v)
  have le : c.rate*scheme.invariant.potential (entered v) ≤ (price c.rate).bound v.hit.1 := by
    change c.rate*(v.hit.1+2) ≤ c.rate*2+c.rate*v.hit.1
    rw [Nat.mul_add];omega
  unfold Call.runs; rw [Machine.frame,entry_vacant_locals vac];exact h.extend le

def scan? (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) := do
  if vac : VacantLocals q 3 then
    let c ← (checker p).certify? q
    return ⟨price c.rate,run c vac⟩
  none
end Vive.Core.Reference.Library.SetScan.Walk
