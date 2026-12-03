-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Growth.Scheme

/-! The capacity planner executes a bounded number of calls
    to the certified growth step; it leaves allocation state
    untouched on either exit. -/
namespace Vive.Core.Reference.Library.WordSet.Growth

open Adapter
private def input : Frame := #[reg .cap,one]
private def output (b : Bool) : Frame := #[reg (if b then .next else .cap),one]
private def grow (c : Step.Worker false p q) (b : Bool) :
    Summary (env (.more b)) p (entry (env (.more b)) q input) 0 :=
  ⟨b,output b,0,c.cost,false,fun x => by
    have d : decide (possible false x.val.x.cap)=b := x.property.2
    have h := c.executes x.val.x
    unfold stepSpec Input.step once at h
    cases b
    · rw [if_neg (of_decide_eq_false d)] at h; exact h
    · rw [if_pos (of_decide_eq_true d)] at h; exact h,by intro n; contradiction⟩
private def worker (p : Checked) : (k : Phase) → Summarize (env k) p
  | .more b => fun q f m => do
    if h : f=input ∧ m=0 then
      let c ← Step.raw? false p q
      return h.1 ▸ h.2 ▸ grow c b
    none
  | _ => fun _ _ _ => none
private theorem cmp (x : Input) : IR.Cmp.lt.eval x.cap.toUInt64 x.need = decide (x.cap<x.need.toNat) := by
  simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (cap_fit x.valid)]
private def reader (p : Checked) (k : Phase) : Reader (env k) p where
  worker := worker p k
  compare op a b := match k,op,a,b with
    | .done,.lt,.ref .cap,.ref .need => some ⟨false,fun x => (cmp x.val.x).trans (decide_eq_false (Nat.not_lt.mpr x.property))⟩
    | .more _,.lt,.ref .cap,.ref .need => some ⟨true,fun x => (cmp x.val.x).trans (decide_eq_true x.property.1)⟩
    | _,_,_,_ => none
abbrev Worker (p : Checked) (proc : CheckedProc) := Implementation spec p proc
private def checker (p : Checked) : Flow.Check scheme p := ⟨phases,covers,reader p,good⟩
def raw? (p : Checked) (proc : CheckedProc) : Option (Worker p proc) := do
  if h : VacantLocals proc 1 then
    let c ← (checker p).certify? proc
    return ⟨⟨c.rate*65,0⟩,fun x => by
      unfold Call.runs; rw [Machine.frame,entry_vacant_locals h]; exact c.runs (entered x)⟩
  none

end Vive.Core.Reference.Library.WordSet.Growth
