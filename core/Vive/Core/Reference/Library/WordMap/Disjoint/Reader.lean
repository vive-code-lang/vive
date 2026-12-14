-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Operations
import Vive.Core.Reference.Library.WordMap.Disjoint.Progress
import Vive.Core.Reference.Library.WordMap.Disjoint.Plan.Reader

/-! Follow allocation and release in order. The nested call must be a
    checked disjoint plan, with the same map, queries, and scratch. -/
namespace Vive.Core.Reference.Library.WordMap.Disjoint
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

private def argsAt (workspace : Data) : Frame :=
  #[.object (.ref (.atom .map)),obj .view,obj workspace]

variable [QueryKey.Reader K] [DecidableEq Instr]
private def worker (p : Checked) : (k : Phase) → Summarize (world K k) p
  | .start o => fun proc f m => do
    if h : f=argsAt .fresh ∧ m=1 ∧ o≠.scratch then
      let d ← Plan.certify? (K:=K) p proc
      return ⟨o != .conflict,argsAt .scratch,1,d.cost,false,fun x => by
        have run:=d.executes x.val.plan
        have ok:=x.val.toRequest.conflict (by rw [x.property.2];exact h.2.2)
        rw [x.property.2] at ok
        rw [h.1,h.2.1,←ok]
        exact run,by intro z;contradiction⟩
    none
  | _ => fun _ _ _ => none

variable (K) in
def reader (p : Checked) (k : Phase) : Reader (world K k) p where
  primitive := primitive K k
  worker := worker p k
  compare op a b := match k,op,a,b with
    | .visit _,.lt,.ref .i,.ref .n => some ⟨true,fun x => by
        change IR.Cmp.lt.eval x.val.i.toUInt64 x.val.r.n.toUInt64=true
        have h:=x.property.2.1
        have size : x.val.r.n<UInt64.size:=x.val.r.fit
        simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h size),
          UInt64.toNat_ofNat_of_lt' size,decide_eq_true h]⟩
    | .done,.lt,.ref .i,.ref .n => some ⟨false,fun x => by
        change IR.Cmp.lt.eval x.val.i.toUInt64 x.val.r.n.toUInt64=_
        simp [IR.Cmp.eval,x.property.2]⟩
    | .visit hit,.eq,.ref .marker,.lit v =>
      if h : v=0 then some ⟨!hit,fun x => by
        subst v;change (x.val.r.marker x.val.i==0)=(!hit)
        cases hit
        · simp [Input.marker,x.property.2.2]
        · exact beq_eq_false_iff_ne.mpr (x.val.r.nonzero x.property.2.2)⟩ else none
    | _,_,_,_ => none
  calculate op a b := match k,op,a,b with
    | .visit true,.sub,.ref .marker,.lit n =>
      if h : n=1 then some ⟨.ref .pos,fun x => by
        subst n;change x.val.r.marker x.val.i-1=(x.val.r.ticket x.val.i).pos
        rw [Input.marker,if_pos x.property.2.2,UInt64.add_sub_cancel];rfl⟩ else none
    | _,.add,.ref .i,.lit n =>
      if h : n=1 then some ⟨.ref .next,fun x => by subst n;exact (UInt64.ofNat_add x.val.i 1).symm⟩ else none
    | _,_,_,_ => none

private def checker (p : Checked) : Flow.Flexible (scheme K) p := ⟨phases,covers,reader K p,sound⟩
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
omit [QueryKey.Reader K] [DecidableEq Instr] in
private theorem run (c : Flow.Proof (scheme K).invariant p q) (vac : VacantLocals q 15) (x : Request K) :
    x.result.runs p q ((price c.rate).bound x.result.units) := by
  have h := c.runs (start x)
  have le : c.rate*(scheme K).invariant.potential (start x) ≤ (price c.rate).bound x.result.units := by
    change c.rate*(x.work+x.r.n+2) ≤ c.rate*2+c.rate*(x.work+x.r.n)
    rw [Nat.mul_add];omega
  unfold Call.runs;rw [Machine.frame,entry_vacant_locals vac]
  exact h.extend le

def certify? (p : Checked) (q : CheckedProc) : Option (Implementation (Request.result (K:=K)) p q) := do
  if vac : VacantLocals q 15 then
    let c ← (checker p).certify? q
    return ⟨price c.rate,run c vac⟩
  none
end Vive.Core.Reference.Library.WordMap.Disjoint
