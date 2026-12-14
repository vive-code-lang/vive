-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Filter.Walk

/-! Check the selected loop, including the returned scan on exhaustion. -/
namespace Vive.Core.Reference.Library.WordSet.Filter.Next
open Adapter
variable {K : Type} [Key K]

private theorem inside (v : Input K k) (h : k=.skip ∨ k=.hit) :
    v.val.1.bin<dirs v.val.1.t.cap := by
  rcases h with rfl | rfl
  · exact v.property.1
  · exact Cursor.active v.val.1.valid (Cursor.live v.property)
private theorem test (v : Input K k) (h : k≠.enter) :
    IR.Cmp.lt.eval v.val.1.bin.toUInt64 (dirs v.val.1.t.cap).toUInt64=(k != .stop) := by
  have fit := dir_fit v.val.1.valid.fits
  rw [cmp_lt (Nat.lt_of_le_of_lt v.val.1.bound fit) fit]
  cases k with
  | enter => contradiction
  | stop => have e : v.val.1.bin=dirs v.val.1.t.cap := v.property;rw [e];simp
  | skip => exact decide_eq_true (inside v (.inl rfl))
  | hit => exact decide_eq_true (inside v (.inr rfl))
private theorem nz (v : Input K .hit) : (encode v.val.1.index==0)=false := by
  let x := v.val.1
  have lt := Nat.lt_of_lt_of_le (x.valid.index (Cursor.live v.property)) x.valid.extent
  have fit : x.index+1<2^64 := Nat.lt_of_le_of_lt lt (cap_fit x.valid.fits)
  change (encode x.index==0)=false
  simp [encode,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit];omega

private def value (k : Phase) : Slot := if k=.skip then .word (.lit 0) else reg .link
private theorem load (v : Input K k) (phase : k=.skip ∨ k=.hit) (f : Frame)
    (src : f.object? i=some (.ref (.atom .meta))) (arg : f.number? a=some (.ref .ptr)) :
    let e := world K k v
    runOp policy (e.slots f) m (.load j i a)=.ok ⟨true,e.slots (f.set! j (value k)),m⟩ := by
  let x := v.val.1
  have view : Directory.Holds ((world K k v).slots f) i x.t.dir := .inr ((world K k v).held src)
  have step := Directory.load (policy:=policy) (m:=m) (k:=j) view x.valid.fits
    (Cursor.backed (inside v phase)) ((world K k v).arg arg)
  have eq : x.t.dir.links x.pos=first x.rest := x.link
  dsimp only;rw [step,eq,Env.put]
  rcases phase with rfl | rfl
  · have no : x.rest=[] := v.property.2
    rw [no];rfl
  · have has : x.rest≠[] := v.property
    rw [Cursor.more has];rfl

private def path (p : Checked) (k) : Reader (world K k) p :=
  let r := (reader (K:=K) p).specialize (Subtype.val : Input K k → _)
  {r with
    primitive op f m := match op with
      | .load j i a =>
        if h : (k=.skip ∨ k=.hit) ∧ f.object? i=some (.ref (.atom .meta)) ∧ f.number? a=some (.ref .ptr) then
          some ⟨true,f.set! j (value k),m,fun x => load x h.1 f h.2.1 h.2.2⟩
        else none
      | op => r.primitive op f m
    compare op a b := match k,op,a,b with
      | t,.lt,.ref .bin,.ref .dirs => if h : t≠.enter then some ⟨t != .stop,fun x => test x h⟩ else none
      | .hit,.eq,.ref .link,.lit n => if h : n=0 then some ⟨false,fun x => by subst n;exact nz x⟩ else none
      | _,_,_,_ => none}
private def checker (p : Checked) : Flow.Flexible (scheme K) p := ⟨phases,covers,path p,sound⟩
private def price (rate : Nat) : Cost := ⟨rate*2,rate⟩
private theorem run (c : Flow.Proof (scheme K).invariant p q) (vac : VacantLocals q 9) (x : Cursor K) :
    (spec x).runs p q ((price c.rate).bound (skipped x)) := by
  have r := c.runs (entered x)
  have eq : (scheme K).invariant.potential (entered x)=2+skipped x := rfl
  rw [eq,Nat.mul_add] at r
  unfold Call.runs
  rw [Machine.frame,entry_vacant_locals vac]
  exact r

private def loop? (p : Checked) (q : CheckedProc) : Option (Implementation (spec (K:=K)) p q) := do
  if v : VacantLocals q 9 then
    let c ← (checker (K:=K) p).certify? q
    return ⟨price c.rate,run c v⟩
  none

namespace Caller
private def live (x : Cursor K) := decide (x.seek.rest≠[])
private def world (K : Type) [Key K] (b) (x : Sample (live (K:=K)) b) : Env Unit Bool where
  scalar _ := 0
  object out := if out then (if b then x.val.seek.probe else x.val.seek.token) else x.val.token
  memory _ := x.val.mem
  policy := x.val.policy
  units := skipped x.val
private def pattern (b : Bool) : Pattern Unit Bool :=
  ⟨#[.object false,.vacant],b,if b then #[.vacant,.object true] else #[.object true,.vacant],0⟩
private theorem meaning (b) (x : Sample (live (K:=K)) b) :
    (pattern b).eval (world K b x)=spec x.val := by
  have e : decide (x.val.seek.rest≠[])=b := x.property
  cases b
  · have no : x.val.seek.rest=[] := Classical.byContradiction (of_decide_eq_false e)
    simp only [spec,answer,if_pos no];rfl
  · simp only [spec,answer,if_neg (of_decide_eq_true e)];rfl
private def calls (p : Checked) (b : Bool) : Summarize (world K b) p := fun q f m => do
  if h : f=(pattern b).args ∧ m=0 then
    let c ← loop? (K:=K) p q
    return ⟨b,(pattern b).out,0,c.cost,false,fun x => by
      have r := c.executes x.val
      rw [←meaning b x] at r
      rw [h.1,h.2];exact r,by intro z;contradiction⟩
  none
def paths (p : Checked) : Cases (spec (K:=K)) Bool Unit Bool p :=
  ⟨[false,true],by decide,live,world K,pattern,meaning,fun b => {worker := calls p b}⟩
end Caller

def certify? (p : Checked) (q : CheckedProc) : Option (Implementation (spec (K:=K)) p q) :=
  loop? p q <|> (Caller.paths p).certify? q
end Vive.Core.Reference.Library.WordSet.Filter.Next
