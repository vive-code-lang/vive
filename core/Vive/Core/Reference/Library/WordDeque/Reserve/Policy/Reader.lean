-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.Policy.Scheme
import Vive.Core.Reference.Library.WordDeque.Metrics

/-! Link each doubling to next_capacity and the final proposal to
    the proved reallocator. Only representable requests that need
    more storage can reach the allocation site. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Reserve
open Adapter

namespace Policy

private def metrics (k : Phase) : Image.Metrics (values (α:=α) k) false α :=
  ⟨fun x => (request k x).deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private theorem carries (x : Input α (.begin_ e b)) :
    IR.Cmp.le.eval x.val.deq.len.toUInt64 (need x.val).toUInt64 = decide (b ≠ .overflow) := by
  have eq : branch x.val = b := x.property
  have carry : IR.Cmp.le.eval x.val.deq.len.toUInt64 (need x.val).toUInt64 = decide (need x.val < 2^64) :=
    addition_fits x.val.valid.length x.val.a.toNat_lt
  simp only [carry,representable,eq]

private theorem greater (x : Input α (.begin_ e b)) (h : b ≠ .overflow) :
    IR.Cmp.lt.eval x.val.deq.cap.toUInt64 (need x.val).toUInt64 = decide (b ≠ .keep) := by
  have eq : branch x.val = b := x.property
  have no : branch x.val ≠ .overflow := by rw [eq]; exact h
  simp only [cmp_lt x.val.valid.word ((representable _).mpr no),increasing _ no,eq]

private theorem below (x : Input α (.begin_ e b)) (h : b ≠ .overflow ∧ b ≠ .keep) :
    IR.Cmp.le.eval (need x.val).toUInt64 9223372036854775808 = decide (b = .grow) := by
  have eq : branch x.val = b := x.property
  have ok : branch x.val ≠ .overflow ∧ branch x.val ≠ .keep := by rw [eq]; exact h
  have le : IR.Cmp.le.eval (need x.val).toUInt64 9223372036854775808 = decide (need x.val ≤ top) :=
    cmp_le ((representable _).mpr ok.1) (by decide)
  simp only [le,permitted _ ok.1 ok.2,eq]

private theorem again (x : Input α (.more b)) :
    IR.Cmp.lt.eval x.val.level.width.toUInt64 (need x.val.g.r).toUInt64 = b :=
  (cmp_lt (fits x.val.level.top_) (fits x.val.g.fits)).trans x.property

private def proposal : Frame := #[reg .trial]
private def double (c : Next.Certificate proc) :
    Summary (env (α:=α) (.more true)) p (entry (env (.more true)) proc proposal) 0 :=
  ⟨true,#[reg .bigger],0,⟨5,0⟩,false,fun x => by
    have lt : x.val.level.width < need x.val.g.r := of_decide_eq_true x.property
    have ok : Next.possible x.val.level.width = true := decide_eq_true (Nat.lt_of_lt_of_le lt x.val.g.fits)
    have run := c.next (p := p) (policy := x.val.g.r.policy) (mem := x.val.g.r.mem) x.val.level.top_
    rw [ok] at run; exact run,by intro n; contradiction⟩

private def allocIn (e : Bool) := #[atom false,reg .head,reg .cap,reg .trial,lit (flag e)]
private def allocOut (e : Bool) := #[atom true,reg .newHead,reg .newCap,reg .trial,lit (flag e)]
private def allocate (c : Reallocate.Certificate p proc α) :
    Summary (env (α:=α) (.issue e b)) p (entry (env (.issue e b)) proc (allocIn e)) 0 :=
  ⟨b,allocOut e,1,⟨c.cost.fixed,0⟩,false,fun x => by
    let r := x.val.forwards e
    have run : Returns p r.r.policy c.cost.fixed (Machine.frame proc (r.args r.ring)) r.r.mem r.outcome.ok
        (r.args r.outcome.deq) r.outcome.mem := c.executes r
    have deliver : r.outcome = result x.val.r e := x.val.result e
    have eq : (result x.val.r e).ok = b := x.property
    rw [deliver,eq] at run; exact run,by intro n; contradiction⟩

private def worker [DecidableEq Instr] (p : Checked) : (s : Phase) → Summarize (env (α:=α) s) p
  | .more true => fun proc frame memory => do
    if h : frame = proposal ∧ memory = 0 then
      let c ← Next.certify? proc
      return h.1 ▸ h.2 ▸ double c.down
    none
  | .issue e _ => fun proc frame memory => do
    if h : frame = allocIn e ∧ memory = 0 then
      let c ← Reallocate.certify? p proc
      return h.1 ▸ h.2 ▸ allocate c
    none
  | _ => fun _ _ _ => none

private def reader [DecidableEq Instr] (p : Checked) (s : Phase) : Reader (env (α:=α) s) p where
  worker := worker p s
  primitive op f m := (metrics s).effect? op f m <|> structured? (values s) op f m
  compare op a b := match s,op,a,b with
    | .begin_ _ t,.le,.ref .len,.ref .need => some ⟨decide (t ≠ .overflow),carries⟩
    | .begin_ _ t,.lt,.ref .cap,.ref .need =>
      if h : t ≠ .overflow then some ⟨decide (t ≠ .keep),fun x => greater x h⟩ else none
    | .begin_ _ t,.le,.ref .need,.lit n =>
      if h : n = 9223372036854775808 ∧ t ≠ .overflow ∧ t ≠ .keep then
        some ⟨decide (t = .grow),fun x => by obtain ⟨rfl,ok⟩ := h; exact below x ok⟩ else none
    | .more v,.lt,.ref .trial,.ref .need => some ⟨v,again⟩
    | _,_,_,_ => none
  calculate op a b := match op,a,b with
    | .add,.ref .len,.ref .additional => some ⟨.ref .need,fun x => by
      let r := request s x
      change r.deq.len.toUInt64 + r.a = (r.deq.len+r.a.toNat).toUInt64; simp⟩
    | _,_,_ => none

private def checker [DecidableEq Instr] (p : Checked) : Flow.Check (scheme (α:=α)) p := ⟨Phase.all,Phase.covers,reader p,sound⟩
structure Certificate (p : Checked) (q : CheckedProc) (α : Type := UInt64) [Resident α] where
  vacant : VacantLocals q 6
  proof : Flow.Proof (scheme (α:=α)).invariant p q
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q α) :=
  if h : VacantLocals q 6 then ((checker p).certify? q).map (Certificate.mk h) else none

theorem Certificate.reserves (c : Certificate p q α) (r : Request α) (e : Bool) :
    let o := result r e
    Returns p r.policy (c.proof.rate*67) (Machine.frame q (params r.deq r.a e)) r.mem
      o.ok (params o.deq r.a e) o.mem := by
  rw [Machine.frame,entry_vacant_locals c.vacant]
  exact c.proof.runs ⟨_,initial r e⟩

end Policy

end Reserve

end Vive.Core.Reference.Library.WordDeque
