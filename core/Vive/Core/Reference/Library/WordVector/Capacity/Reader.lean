-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Capacity.Storage

/-! Validate all capacity paths through the actual selected instruction
    stream, including overflow refusal and the exact-growth fallback. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Capacity
open Adapter

variable {s : Label} {q : Operation}

private theorem fit (x : Input q s) : fits x.val.vec.cap = s.tests.canGrow :=
  congrArg Tests.canGrow x.tests

private def growthInput : Frame := #[reg .cap,.vacant]
private def growthSummary (c : Growth.Certificate proc) :
    Summary (env (q := q) (s := s)) p (entry env proc growthInput) 0 where
  ok := s.tests.canGrow
  out := #[reg .cap,if s.tests.canGrow then reg .growth else .vacant]
  final := 0
  cost := ⟨5,0⟩
  guardOnly := false
  returns x := by
    have r := c.chooses (p := p) (m := x.val.mem) (policy := x.val.policy) x.val.valid.fits
    rw [Growth.output,fit x] at r
    cases h : s.tests.canGrow <;> rw [h] at r <;> exact r
  preflight := by intro h; contradiction

private def worker [DecidableEq Instr] (p : Checked) (q : Operation) (s : Label) :
    Summarize (env (q := q) (s := s)) p := fun proc f m => do
  if h : m = 0 ∧ f = growthInput then
    let c ← Growth.certify? proc
    return h.1 ▸ h.2 ▸ growthSummary c.down
  none

private theorem carry (x : Input q s) :
    IR.Cmp.le.eval x.val.vec.len.toUInt64 (required x.val).toUInt64 = s.tests.representable :=
  (addition_fits x.val.valid.length x.val.a.toNat_lt).trans (congrArg Tests.representable x.tests)

private theorem full (x : Input .room s) :
    IR.Cmp.le.eval x.val.vec.cap.toUInt64 x.val.vec.len.toUInt64 = s.tests.more :=
  (cmp_le x.val.valid.fits x.val.valid.length).trans (congrArg Tests.more x.tests)

private theorem more (x : Input .reserve s) (h : s.tests.representable) :
    IR.Cmp.lt.eval x.val.vec.cap.toUInt64 (required x.val).toUInt64 = s.tests.more := by
  have ok : required x.val < 2^64 := of_decide_eq_true ((congrArg Tests.representable x.tests).trans h)
  exact (cmp_lt x.val.valid.fits ok).trans (congrArg Tests.more x.tests)

private theorem fallback (x : Input q s) (h : s.tests.representable) (can : s.tests.canGrow) :
    IR.Cmp.lt.eval (growth x.val.vec.cap).toUInt64 (required x.val).toUInt64 = s.tests.tooSmall := by
  have a : required x.val < 2^64 := of_decide_eq_true ((congrArg Tests.representable x.tests).trans h)
  have b : growth x.val.vec.cap < 2^64 := of_decide_eq_true ((fit x).trans can)
  exact (cmp_lt b a).trans (congrArg Tests.tooSmall x.tests)

private def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Label) :
    Reader (env (q := q) (s := s)) p where
  worker := worker p q s
  primitive := primitive q s
  compare f a b := match f,a,b with
    | .le,.ref .len,.ref .required => some ⟨s.tests.representable,carry⟩
    | .le,.ref .cap,.ref .len =>
      if h : q = .room then some ⟨s.tests.more,fun x => by subst q; exact full x⟩ else none
    | .lt,.ref .cap,.ref .required =>
      if h : q = .reserve ∧ s.tests.representable then
        some ⟨s.tests.more,fun x => by obtain ⟨rfl,h⟩ := h; exact more x h⟩ else none
    | .lt,.ref .growth,.ref .required =>
      if h : s.tests.representable ∧ s.tests.canGrow then
        some ⟨s.tests.tooSmall,fun x => fallback x h.1 h.2⟩ else none
    | _,_,_ => none
  calculate f a b := match f,a,b with
    | .add,.ref .len,.ref .arg =>
      some ⟨.ref .required,fun x => by
        change x.val.vec.len.toUInt64+x.val.a = (x.val.vec.len+x.val.a.toNat).toUInt64
        simp⟩
    | _,_,_ => none

private def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) (raw : Bool) :
    Cases (q.spec raw) Label Mark State p where
  all := labels
  covers := Label.covers
  classify := q.label
  world _ := env
  pattern := pattern q raw
  meaning := meaning q raw
  reader := reader p q

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  Mutation.certify? (cases_ p q false) proc q.arity

def worker? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) :
    Option (Capacity.Worker p proc q) := (cases_ p q true).certify? proc

end Capacity

end Vive.Core.Reference.Library.WordVector
