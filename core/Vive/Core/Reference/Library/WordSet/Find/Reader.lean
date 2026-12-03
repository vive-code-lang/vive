-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Find.Access

/-! Prove the selected find procedure by following the actual
    link-load, resident borrow and equality helper at each
    iteration. The caller receives the predecessor on a miss. -/
namespace Vive.Core.Reference.Library.WordSet.Find

open Adapter
private theorem nz (x : Input (.visit b)) : (encode x.val.fst == 0) = false := by
  have le := Cursor.inside x.property.1
  have fit := cap_fit x.val.r.valid.fits
  have lt : x.val.fst+1 < 2^64 := Nat.lt_of_le_of_lt le fit
  simp [encode,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' lt]; omega
private theorem previous (i : Nat) : encode i-1=i.toUInt64 := by simp [encode]
private theorem width (c : Nat) : mask c+1=(dirs c).toUInt64 := by simp [mask]

private def reader (p : Checked) (k : Phase) : Reader (world k) p where
  primitive := primitive k
  compare op a b := match k,op,a,b with
    | .visit eq,.eq,.ref .item,.ref .key => some ⟨eq,fun x => x.property.2⟩
    | .visit _,.eq,.ref .link,.lit v => if h : v=0 then some ⟨false,fun x => by subst v; exact nz x⟩ else none
    | _,_,_,_ => none
  calculate op a b := match op,a,b with
    | .band,.ref .hash,.ref .mask => some ⟨.ref .home,fun x => (bucket_word x.val.t.cap x.val.r.key).symm⟩
    | .sub,.ref .link,.lit n => if h : n=1 then some ⟨.ref .idx,fun x => by subst n; exact previous _⟩ else none
    | .add,.ref .mask,.lit n => if h : n=1 then some ⟨.ref .dirs,fun x => by subst n; exact width _⟩ else none
    | .add,.ref .dirs,.ref .idx => some ⟨.ref .next,fun _ => (UInt64.ofNat_add ..).symm⟩
    | _,_,_ => none

private def checker (p : Checked) : Flow.Flexible scheme p := ⟨phases,covers,reader p,sound⟩
abbrev Worker (p : Checked) (q : CheckedProc) := Implementation spec p q
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem run (c : Flow.Proof scheme.invariant p q) (vac : VacantLocals q 2) (r : Request) :
    (spec r).runs p q ((price c.rate).bound r.t.top) := by
  have h := c.runs (entered r)
  have le : c.rate*scheme.invariant.potential (entered r) ≤ (price c.rate).bound r.t.top := by
    change c.rate*(r.nodes.length+2) ≤ c.rate*2+c.rate*r.t.top
    have lt := Nat.mul_le_mul_left c.rate (show r.nodes.length ≤ r.t.top from r.valid.steps _)
    rw [Nat.mul_add]; omega
  unfold Call.runs; rw [Machine.frame,entry_vacant_locals vac]; exact h.extend le

def raw? (p : Checked) (q : CheckedProc) : Option (Worker p q) := do
  if v : VacantLocals q 2 then
    let c ← (checker p).certify? q
    return ⟨price c.rate,run c v⟩
  none

end Vive.Core.Reference.Library.WordSet.Find
