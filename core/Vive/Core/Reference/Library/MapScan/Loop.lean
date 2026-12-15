-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Walk

/-! Replay the sparse mask loads and the shared bucket access. -/
namespace Vive.Core.Reference.Library.MapScan.Walk
open Adapter
theorem inside (x : Input .refill) : x.val.g<x.val.t.width :=
  Nat.lt_of_le_of_lt x.property.2 (x.val.found x.property.1.live).2
theorem index (x : Input .refill) : x.val.g.toUInt64.toNat=x.val.g :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (inside x) x.val.t.fits)
private theorem source (x : Input k) (s : Frame) (h : s.object? i=some (.ref (.atom .row))) :
    liveAt ((world k x).slots s) i=.ok (.reference x.val.t.row) :=
  (world k x).held h
def primitive (k : Phase) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world k) op f m) :=
  match k,op with
  | .refill, .scap n i =>
    if h : f.object? i=some (.ref (.atom .row)) then
      some ⟨true,f.set! n (reg .cap),m,fun x => by
        dsimp only;rw [x.val.t.capacity (source x f h),Env.put];rfl⟩ else none
  | .refill, .smask n i a =>
    if h : f.object? i=some (.ref (.atom .row)) ∧ f.number? a=some (.ref .group) then
      some ⟨true,f.set! n (reg .loaded),m,fun x => by
        have addr : readArg ((world .refill x).slots f) a=.ok x.val.g.toUInt64 :=
          (world .refill x).arg h.2
        simp only [runOp,readIndexed,source x f h.1,Table.row,addr,index,x.val.fill x.property.1.start,
          Env.put,bind,Except.bind,pure,Except.pure];rfl⟩ else none
  | .found, .countZeros .low n a =>
    if h : f.number? a=some (.ref .ready) then
      some ⟨true,f.set! n (reg .lane),m,fun x => by
        have bits : readArg ((world .found x).slots f) a=.ok (x.val.bits x.val.g) :=
          (world .found x).arg h
        simp only [runOp,bits,x.property.count,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩ else none
  | .found, .borrowCell j i a =>
    if h : f.object? i=some (.ref (.atom .row)) ∧ f.number? a=some (.ref .pos) then
      some ⟨true,f.set! j bucket,m,fun x => by
        have addr : readArg ((world .found x).slots f) a=.ok x.val.pos.toUInt64 :=
          (world .found x).arg h.2
        dsimp only;rw [x.val.borrow x.property.live (source x f h.1) addr,Env.put];rfl⟩ else none
  | k,other => structured? (fun x : Input k => env x.val) other f m

private theorem done (x : Input (.enter b)) : (x.val.remaining.toUInt64 == 0) = !b := by
  have h := x.val.present.symm.trans x.property.2
  cases b
  · have := of_decide_eq_false h
    simp [show x.val.remaining=0 by omega]
  · have nz := of_decide_eq_true h
    simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' x.val.left_fit,nz]
private theorem room (x : Input .refill) : IR.Cmp.lt.eval x.val.g.toUInt64 x.val.t.width.toUInt64=true := by
  simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,Table.width_word,index];exact decide_eq_true (inside x)
private theorem advance (x : Input .found) : x.val.remaining.toUInt64-1=x.val.advance.remaining.toUInt64 := by
  rw [x.val.step x.property.live]
  change UInt64.ofNat (x.val.advance.remaining+1)-1=UInt64.ofNat x.val.advance.remaining
  rw [UInt64.ofNat_add];simp
private def reader (p : Checked) (k : Phase) : Reader (world k) p where
  primitive := primitive k
  compare op a b := match k,op,a,b with
    | .enter live,.eq,.ref .left,.lit n =>
      if h : n=0 then some ⟨!live,fun x => by subst n;exact done x⟩ else none
    | .refill,.eq,.ref .ready,.lit n => if h : n=0 then some ⟨true,fun x => by
        subst n;exact beq_iff_eq.mpr (x.val.blank x.property.1.multiple x.property.2)⟩ else none
    | .found,.eq,.ref .ready,.lit n => if h : n=0 then some ⟨false,fun x => by
        subst n;exact beq_eq_false_iff_ne.mpr x.property.nonzero⟩ else none
    | .refill,.lt,.ref .group,.ref .cap => some ⟨true,room⟩
    | _,_,_,_ => none
  calculate op a b := match k,op,a,b with
    | .refill,.add,.ref .group,.lit n => if h : n=64 then some ⟨.ref .refill,fun _ => by
        subst n;exact (UInt64.ofNat_add ..).symm⟩ else none
    | .found,.sub,.ref .ready,.lit n => if h : n=1 then some ⟨.ref .less,fun _ => by subst n;rfl⟩ else none
    | .found,.band,.ref .ready,.ref .less => some ⟨.ref .finalBits,fun x => by
        change _ = x.val.advance.bits x.val.advance.group
        rw [x.property.target];exact x.property.clear⟩
    | .found,.sub,.ref .group,.lit n => if h : n=64 then some ⟨.ref .base,fun x => by
        subst n;exact (UInt64.ofNat_sub x.property.base).symm⟩ else none
    | .found,.add,.ref .base,.ref .lane => some ⟨.ref .pos,fun x => by
        change _ = x.val.pos.toUInt64
        rw [←x.property.address];exact (UInt64.ofNat_add ..).symm⟩
    | .found,.sub,.ref .left,.lit n => if h : n=1 then some ⟨.ref .finalLeft,fun x => by
        subst n;exact advance x⟩ else none
    | _,_,_,_ => none

private def checker (p : Checked) (pc : Nat) : Flow.Flexible (scheme pc) p := ⟨phases,covers,reader p,sound pc⟩
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem run (c : Flow.Proof (scheme pc).invariant p q) (vac : VacantLocals q 9) (x : Request) :
    x.lendBucket.runs p q ((price c.rate).bound (x.groups x.group)) := by
  have h := c.runs (entered x)
  have le : c.rate*(scheme pc).invariant.potential (entered x) ≤ (price c.rate).bound (x.groups x.group) := by
    change c.rate*(x.groups x.group+2) ≤ c.rate*2+c.rate*x.groups x.group
    rw [Nat.mul_add];omega
  unfold Call.runs; rw [Machine.frame,entry_vacant_locals vac];exact h.extend le
def certify? (p : Checked) (q : CheckedProc) : Option (Implementation Request.lendBucket p q) := do
  if vac : VacantLocals q 9 then
    let pc ← q.code.findSome? fun | .step (.borrowCell ..) _ retry => some retry | _ => none
    let c ← (checker p pc).certify? q
    return ⟨price c.rate,run c vac⟩
  none
end Vive.Core.Reference.Library.MapScan.Walk
