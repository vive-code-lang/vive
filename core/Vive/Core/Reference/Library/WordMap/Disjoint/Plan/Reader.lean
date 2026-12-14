-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Plan.Operations
import Vive.Core.Reference.Library.WordMap.Disjoint.Plan.Progress

namespace Vive.Core.Reference.Library.WordMap.Disjoint.Plan
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

private def probe (b : Bool) : Pattern Mark Data :=
  let arg := #[obj .map,obj .query,.vacant,.vacant]
  ⟨arg,b,if b then #[obj .map,obj .query,reg .slot,obj .bucket] else arg,0⟩
private theorem describes (b : Bool) (x : Group K (.lookup b)) :
    (probe b).eval (world K (.lookup b) x)=Borrow.locate x.val.call := by
  have e : x.val.call.hit.isSome=b := x.property.2
  simp only [Borrow.locate,Borrow.spec,MapProbe.Borrow.call,Option.isSome_map',e]
  cases b <;> rfl

private theorem lt {i n : Nat} (hi : i<UInt64.size) (hn : n<UInt64.size) :
    IR.Cmp.lt.eval i.toUInt64 n.toUInt64=decide (i<n) := by
  simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' hi,UInt64.toNat_ofNat_of_lt' hn]
private theorem Cursor.fit (x : Cursor K) : x.i<UInt64.size := Nat.lt_of_le_of_lt x.bound x.r.fit
private theorem same (i : Nat) : IR.Cmp.lt.eval i.toUInt64 i.toUInt64=false := by simp [IR.Cmp.eval]

variable [QueryKey.Reader K] [DecidableEq Instr]
private def worker (p : Checked) : (k : Phase) → Summarize (world K k) p
  | .lookup b => fun proc f m => do
    let t := probe b
    if h : f=t.args ∧ m=0 then
      let d ← (Borrow.locator (K:=K) p).certify? proc
      return ⟨t.ok,t.out,0,d.cost,false,fun x => by
        have run := d.executes x.val.call
        rw [←describes b x] at run
        rw [h.1,h.2];exact run,by intro z;contradiction⟩
    none
  | _ => fun _ _ _ => none

variable (K) in
def reader (p : Checked) (k : Phase) : Reader (world K k) p where
  primitive := primitive K k
  worker := worker p k
  compare op a b := match k,op,a,b with
    | .lookup _,.lt,.ref .i,.ref .n => some ⟨true,fun x =>
        (lt x.val.fit x.val.r.fit).trans (decide_eq_true x.property.1)⟩
    | .done,.lt,.ref .i,.ref .n => some ⟨false,fun x => by
        change IR.Cmp.lt.eval x.val.i.toUInt64 x.val.r.n.toUInt64=_
        rw [show x.val.i=x.val.r.n from x.property,same]⟩
    | .scan _,.lt,.ref .j,.ref .i => some ⟨true,fun x =>
        (lt (Nat.lt_trans x.property.2.1 x.val.fit) x.val.fit).trans (decide_eq_true x.property.2.1)⟩
    | .write,.lt,.ref .j,.ref .i => some ⟨false,fun x => by
        change IR.Cmp.lt.eval x.val.j.toUInt64 x.val.i.toUInt64=_
        rw [x.property.2,same]⟩
    | .scan collision,.eq,.ref .prior,.ref .marker => some ⟨collision,fun x => x.property.2.2⟩
    | _,_,_,_ => none
  calculate op a b := match k,op,a,b with
    | .lookup true,.add,.ref .slot,.lit n =>
      if h : n=1 then some ⟨.ref .marker,fun x => by
        subst n;change x.val.call.slot+1=x.val.marker
        rw [Cursor.marker,Input.marker,if_pos x.property.2];rfl⟩ else none
    | _,.add,.ref .i,.lit n =>
      if h : n=1 then some ⟨.ref .next,fun x => by subst n;exact (UInt64.ofNat_add x.val.i 1).symm⟩ else none
    | _,.add,.ref .j,.lit n =>
      if h : n=1 then some ⟨.ref .checked,fun x => by subst n;exact (UInt64.ofNat_add x.val.j 1).symm⟩ else none
    | _,_,_,_ => none

private def checker (p : Checked) : Flow.Flexible (scheme K) p := ⟨phases,covers,reader K p,sound⟩
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
omit [QueryKey.Reader K] [DecidableEq Instr] in
private theorem run (c : Flow.Proof (scheme K).invariant p q) (vac : VacantLocals q 11) (r : Request K) :
    (spec r).runs p q ((price c.rate).bound (r.r.work 0 r.r.n)) := by
  have h := c.runs (start r)
  have le : c.rate*(scheme K).invariant.potential (start r) ≤ (price c.rate).bound (r.r.work 0 r.r.n) := by
    change c.rate*(r.r.work 0 r.r.n+2) ≤ c.rate*2+c.rate*r.r.work 0 r.r.n
    rw [Nat.mul_add];omega
  unfold Call.runs;rw [Machine.frame,entry_vacant_locals vac]
  exact h.extend le

def certify? (p : Checked) (q : CheckedProc) : Option (Implementation (spec (K:=K)) p q) := do
  if vac : VacantLocals q 11 then
    let c ← (checker p).certify? q
    return ⟨price c.rate,run c vac⟩
  none
end Vive.Core.Reference.Library.WordMap.Disjoint.Plan
