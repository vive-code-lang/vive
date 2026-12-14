-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Relation.Walk
import Vive.Core.Reference.Library.WordSet.Read.Reader

/-! Follow resident borrows and the selected membership worker.
    A vacancy advances the index without changing the resident count. -/
namespace Vive.Core.Reference.Library.WordSet.Relation.Walk
open Adapter
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]
variable {f : Frame}

private theorem stored (x : Cursor K) (h : x.remaining≠0) :
    x.v.left.row.cells[x.at_.toUInt64.toNat]?=some (x.head.map WordDeque.Resident.value) := by
  have lt := Nat.lt_of_lt_of_le (Cursor.inside h) x.v.src.extent
  rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans lt (cap_fit x.v.src.fits)),x.v.left.row.read _ lt];rfl

private def access (k : Phase) (f : Frame) (m j i a)
    (s : f.object? i=some (.ref (.atom .row))) (addr : f.number? a=some (.ref .slot)) :
    Option (Adapter.Effect (world K k) (.borrowCell j i a) f m) := match k with
  | .key b => some ⟨true,f.set! j key,m,fun x => by
    let e := world K (.key b) x
    have src : WordDeque.Image.Holds (e.slots f) i x.val.v.left.row := .inr (e.held s)
    have idx : readArg (e.slots f) a=.ok x.val.at_.toUInt64 := e.arg addr
    have data := stored x.val x.property.1
    rw [x.property.2.1] at data
    dsimp only; rw [src.borrow idx data,Env.put];rfl⟩
  | .hole => some ⟨false,f,m,fun x => by
    let e := world K .hole x
    have src : liveAt (e.slots f) i=.ok (.reference x.val.v.left.row.storage) := e.held s
    have idx : readArg (e.slots f) a=.ok x.val.at_.toUInt64 := e.arg addr
    have data := stored x.val x.property.1
    rw [x.property.2] at data
    change runOp e.policy (e.slots f) (e.memory m) (.borrowCell j i a)=.ok ⟨false,e.slots f,e.memory m⟩
    simp only [runOp,src,WordDeque.Image.storage,idx,data,bind,Except.bind,pure,Except.pure]; rfl⟩
  | _ => none
private def primitive (k : Phase) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (world K k) op f m) :=
  match op with
  | .borrowCell j i a =>
    if h : f.object? i=some (.ref (.atom .row)) ∧ f.number? a=some (.ref .slot)
      then access k f m j i a h.1 h.2 else none
  | other => structured? (env (K:=K) k) other f m

private def callArgs (ret : Slot) : Frame := #[right,key,ret]
private def request (x : Cursor K) : Request K := ⟨x.v.right,x.v.rightOK,x.item,x.v.mem,x.v.policy⟩
private def probe (b : Bool) (c : Implementation (Read.spec (K:=K) .contains) p q) :
    Summary (world K (.key b)) p (entry (world K (.key b)) q (callArgs .vacant)) 0 :=
  ⟨true,callArgs (reg .found),0,c.cost,false,fun x => c.executes (request x.val),by intro n;contradiction⟩
private def worker [Hash.Select K] [Find.Compare K] (p : Checked) : (k : Phase) → Summarize (world K k) p
  | .key b => fun q f m => do
    if h : f=callArgs .vacant ∧ m=0 then
      let c ← Read.certify? .contains p q
      return h.1 ▸ h.2 ▸ probe b c
    none
  | _ => fun _ _ _ => none

private theorem nz (x : Cursor K) (h : x.remaining≠0) : (x.remaining.toUInt64 == 0)=false := by
  simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' x.bounded,h]
private theorem flags (a b : Bool) : (Read.flag a == Read.flag b)=(a==b) := by cases a <;> cases b <;> rfl
private def reader [Hash.Select K] [Find.Compare K] (p : Checked) (k : Phase) : Reader (world K k) p where
  worker := worker p k
  primitive := primitive k
  compare op a b := match k,op,a,b with
    | .done,.eq,.ref .remaining,.lit n => if h : n=0 then some ⟨true,fun x => by
        subst n; change (x.val.remaining.toUInt64 == 0)=true; rw [show x.val.remaining=0 from x.property];rfl⟩ else none
    | .hole,.eq,.ref .remaining,.lit n => if h : n=0 then some ⟨false,fun x => by subst n;exact nz x.val x.property.1⟩ else none
    | .key _,.eq,.ref .remaining,.lit n => if h : n=0 then some ⟨false,fun x => by subst n;exact nz x.val x.property.1⟩ else none
    | .key ok,.eq,.ref .found,.ref .want => some ⟨ok,fun x => (flags ..).trans x.property.2.2⟩
    | _,_,_,_ => none
  calculate op a b := match k,op,a,b with
    | _,.add,.ref .slot,.lit n => if h : n=1 then some ⟨.ref .next,fun _ => by subst n;exact (UInt64.ofNat_add ..).symm⟩ else none
    | .key _,.sub,.ref .remaining,.lit n => if h : n=1 then some ⟨.ref .fewer,fun x => by
        subst n;exact (UInt64.ofNat_sub (Nat.pos_of_ne_zero x.property.1)).symm⟩ else none
    | _,_,_,_ => none

private def checker [Hash.Select K] [Find.Compare K] (p : Checked) : Flow.Flexible (scheme K) p := ⟨phases,covers,reader p,sound⟩
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem run (c : Flow.Proof (scheme K).invariant p q) (vac : VacantLocals q 5) (v : Visit K) :
    v.spec.runs p q ((price c.rate).bound v.units) := by
  have h := c.runs (entered v)
  have le : c.rate*(scheme K).invariant.potential (entered v) ≤ (price c.rate).bound v.units := by
    change c.rate*(v.units+2) ≤ c.rate*2+c.rate*v.units
    rw [Nat.mul_add];omega
  unfold Call.runs; rw [Machine.frame,entry_vacant_locals vac];exact h.extend le

def certify? [Hash.Select K] [Find.Compare K] (p : Checked) (q : CheckedProc) : Option (Implementation (Visit.spec (K:=K)) p q) := do
  if vac : VacantLocals q 5 then
    let c ← (checker (K:=K) p).certify? q
    return ⟨price c.rate,run c vac⟩
  none

end Vive.Core.Reference.Library.WordSet.Relation.Walk
