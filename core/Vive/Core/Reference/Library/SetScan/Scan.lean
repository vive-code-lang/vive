-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetScan.Walk

namespace Vive.Core.Reference.Library.SetScan.Walk
open Adapter
private theorem stored (x : Cursor) (h : x.at_<x.t.top) :
    x.t.backing[x.start.toNat]?.join=x.head := by
  unfold Table.backing Cursor.head
  simp only [Request.at_] at *
  rw [List.getElem?_toArray,List.getElem?_append_left h]

private def obj (v : Data) : Slot := .object (.atom v)
private def source (own : Bool) : Part := if own then .atom .row else .ref (.atom .row)
private def fetch (own : Bool) (j i : Nat) (a : Arg) : Op := if own then .stake i a j else .borrowCell j i a
private def result (own : Bool) (f : Frame) (j i : Nat) :=
  if own then (f.set! i (obj .taken)).set! j (obj .key) else f.set! j key
private theorem held {f : Frame} (x : Input k) (s : f.object? i=some (source own)) :
    liveAt ((world k x).slots f) i=.ok (if own then x.val.t.storage else .reference x.val.t.storage) := by
  cases own <;> exact (world k x).held s

private def access (own : Bool) (k : Phase) (f : Frame) (m j i a)
    (s : f.object? i=some (source own)) (addr : f.number? a=some (.ref .slot)) :
    Option (Adapter.Effect (world k) (fetch own j i a) f m) := match k with
  | .key => some ⟨true,result own f j i,m,fun x => by
    have src := held x s
    have idx : readArg ((world .key x).slots f) a=.ok x.val.start := (world .key x).arg addr
    have data := (stored x.val x.property.1).trans x.property.2
    cases own <;>
      simp only [fetch,result,Bool.false_eq_true,↓reduceIte,runOp,readIndexed,src,Table.storage,idx,data,
        bind,Except.bind,pure,Except.pure,Env.put] <;> rfl⟩
  | .hole => some ⟨false,f,m,fun x => by
    have src := held x s
    have idx : readArg ((world .hole x).slots f) a=.ok x.val.start := (world .hole x).arg addr
    have data := (stored x.val x.property.1).trans x.property.2
    cases own <;>
      simp only [fetch,Bool.false_eq_true,↓reduceIte,runOp,readIndexed,src,Table.storage,idx,data,
        bind,Except.bind,pure,Except.pure]⟩
  | _ => none

theorem occupied (v : Input .key) : v.val.t.slots[v.val.at_]?=some (some v.val.item) := by
  have hit : v.val.t.slots[v.val.at_]?.join=some v.val.item := v.property.2
  cases eq : v.val.t.slots[v.val.at_]? <;> simp_all

private def put (f : Frame) (m i a j) (s : f.object? i=some (.atom .taken))
    (addr : f.number? a=some (.ref .slot)) (src : f.object? j=some (.atom .key)) :
    Adapter.Effect (world .key) (.sput i a j) f m :=
  ⟨true,(f.set! j .vacant).set! i (obj .row),m,fun x => by
    let e := world .key x
    have row_ : liveAt (e.slots f) i=.ok (x.val.t.taken x.val.at_) := e.held s
    have idx : readArg (e.slots f) a=.ok x.val.start := e.arg addr
    have item : liveAt (e.slots f) j=.ok x.val.item := e.held src
    obtain ⟨vac,put_⟩ := x.val.t.restore (occupied x)
    unfold Request.at_ at vac put_ row_
    change runOp e.policy (e.slots f) (e.memory m) (.sput i a j)=_
    simp only [runOp,readIndexed,row_,Table.taken,idx,vac,item,put_,bind,Except.bind,pure,Except.pure,Env.put];rfl⟩

private def primitive (k : Phase) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (world k) op f m) :=
  match k,op with
  | k,.stake i a j =>
    if h : f.object? i=some (.atom .row) ∧ f.number? a=some (.ref .slot)
      then access true k f m j i a h.1 h.2 else none
  | .key,.sput i a j =>
    if h : f.object? i=some (.atom .taken) ∧ f.number? a=some (.ref .slot) ∧ f.object? j=some (.atom .key)
      then some (put f m i a j h.1 h.2.1 h.2.2) else none
  | k,.borrowCell j i a =>
    if h : f.object? i=some (.ref (.atom .row)) ∧ f.number? a=some (.ref .slot)
      then access false k f m j i a h.1 h.2 else none
  | k,other => structured? (fun x : Input k => env x.val) other f m

private theorem lt (x : Cursor) :
    IR.Cmp.lt.eval x.start x.t.top.toUInt64 = decide (x.at_<x.t.top) := by
  simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (top_fit x.toRequest),Request.at_]
def reader (p : Checked) (k : Phase) : Reader (world k) p where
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

private def checker (own : Bool) (p : Checked) : Flow.Flexible (scheme own) p :=
  ⟨phases,covers,reader p,sound own⟩
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem run (c : Flow.Proof (scheme own).invariant p q) (vac : VacantLocals q (locals own)) (v : Request) :
    (payload own v).runs p q ((price c.rate).bound (payload own v).units) := by
  have h := c.runs (entered v)
  have le : c.rate*(scheme own).invariant.potential (entered v) ≤ (price c.rate).bound v.hit.1 := by
    change c.rate*(v.hit.1+2) ≤ c.rate*2+c.rate*v.hit.1
    rw [Nat.mul_add];omega
  unfold Call.runs; rw [Machine.frame,entry_vacant_locals vac]
  cases own <;> exact h.extend le

private def loop? (own : Bool) (p : Checked) (q : CheckedProc) : Option (Implementation (payload own) p q) := do
  if vac : VacantLocals q (locals own) then
    let c ← (checker own p).certify? q
    return ⟨price c.rate,run c vac⟩
  none
def scan? (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) := loop? false p q
def visit? (p : Checked) (q : CheckedProc) : Option (Implementation (Adapter.Visit.call ∘ Request.visit) p q) :=
  Adapter.Visit.certify? Request.visit (loop? true p) q
end Vive.Core.Reference.Library.SetScan.Walk
