-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetProbe.Access

/-! Follow the selected chain and key comparison workers, charging
    one comparison for each visited resident. -/
namespace Vive.Core.Reference.Library.SetProbe
open Adapter
open WordSet (encode cap_fit mask dirs)
variable {K : Keys α}

structure Pair (α : Type) where
  item : α
  key : α
  policy : RunPolicy
  mem : Memory
def comparison (K : Keys α) (x : Pair α) : Call :=
  let fields := fun vote => #[some (.reference (K.value x.item)),some (.reference (K.value x.key)),word vote]
  ⟨fields 1,x.mem,x.policy,K.work x.key,true,fields (if K.same x.item x.key then 1 else 0),x.mem⟩

abbrev Compare (K : Keys α) (p : Checked) := ∀ q, Option (Implementation (comparison K) p q)
private def pair (v : UInt64) : Frame := #[ref .item,ref .key,lit v]
private def workers (compare? : Compare K p) (k : Phase) : Summarize (world K k) p := match k with
  | .visit b => fun q f m => do
    if h : f=pair 1 then
      let c ← compare? q
      return ⟨true,pair (if b then 1 else 0),m,c.cost,false,fun x => by
        have e : K.same x.val.item x.val.r.key=b := x.property.2
        have run_ := c.executes ⟨x.val.item,x.val.r.key,x.val.r.policy,x.val.r.mem⟩
        simp only [Call.runs,comparison,e] at run_
        rw [h]
        exact run_,by intro z;contradiction⟩
    none
  | _ => fun _ _ _ => none

private theorem nz (x : Input K (.visit b)) : (encode x.val.fst == 0) = false := by
  have le := Cursor.inside x.property.1
  have fit := cap_fit x.val.r.fits
  have lt : x.val.fst+1 < 2^64 := Nat.lt_of_le_of_lt le fit
  simp [encode,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' lt]; omega
private theorem previous (i : Nat) : encode i-1=i.toUInt64 := by simp [encode]
private theorem width (c : Nat) : mask c+1=(dirs c).toUInt64 := by simp [mask]

private def reader (compare? : Compare K p) (k : Phase) : Reader (world K k) p where
  primitive := primitive k
  worker := workers compare? k
  compare op a b := match k,op,a,b with
    | .visit _,.eq,.ref .link,.lit v => if h : v=0 then some ⟨false,fun x => by subst v;exact nz x⟩ else none
    | _,_,_,_ => none
  calculate op a b := match op,a,b with
    | .band,.ref .hash,.ref .mask => some ⟨.ref .home,fun _ => UInt64.ofNat_toNat.symm⟩
    | .sub,.ref .link,.lit n => if h : n=1 then some ⟨.ref .idx,fun x => by subst n;exact previous _⟩ else none
    | .add,.ref .mask,.lit n => if h : n=1 then some ⟨.ref .dirs,fun x => by subst n;exact width _⟩ else none
    | .add,.ref .dirs,.ref .idx => some ⟨.ref .next,fun _ => (UInt64.ofNat_add ..).symm⟩
    | _,_,_ => none

def linkReader (p : Checked) (k : Phase) : Reader (world K k) p :=
  reader (fun _ => none) k

private def checker (compare? : Compare K p) : Flow.Flexible (scheme K) p :=
  ⟨phases,covers,reader compare?,sound⟩
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem run_ (c : Flow.Proof (scheme K).invariant p q) (vac : VacantLocals q 2) (r : Query K) :
    (spec r).runs p q ((price c.rate).bound r.work) := by
  have h := c.runs (entered r)
  have eq : (scheme K).invariant.potential (entered r) = 2+r.work := by
    change 1+(1+K.work r.key)*(r.cut.before.length+1)=2+r.work
    unfold Query.work
    rw [Nat.mul_succ];omega
  rw [eq,Nat.mul_add] at h
  unfold Call.runs
  rw [Machine.frame,entry_vacant_locals vac]
  exact h

def certify? (compare? : Compare K p) (q : CheckedProc) : Option (Implementation (spec (k:=K)) p q) := do
  if v : VacantLocals q 2 then
    let c ← (checker compare?).certify? q
    return ⟨price c.rate,run_ c v⟩
  none

end Vive.Core.Reference.Library.SetProbe
