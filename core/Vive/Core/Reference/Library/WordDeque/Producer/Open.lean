-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Producer.Model

/-! Connect the two producer paths to the selected reserve or truncate worker. -/
namespace Vive.Core.Reference.Library.WordDeque.Producer
open Adapter
namespace Open

private def count (t : Path) : Slot := if t.grows then .word (.ref .need) else target
private def frame (t : Path) (out : Bool) : Frame := #[dest (out && t.ok),count t]
private def metric (t : Path) : Image.Metrics (values (t:=t)) false Value :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private def cut (c : Resize.Worker p proc .cut Value) :
    Summary (env .cut) p (entry (env .cut) proc (frame .cut false)) 0 :=
  ⟨true,frame .cut true,1,c.cost,false,fun x => by
    let r := x.val
    let o := prepared r
    have run := c.executes r
    unfold Resize.Kind.raw at run
    rw [←truncated x] at run
    change Returns p r.policy (c.cost.bound (Resize.excess r)) (Machine.frame proc (Resize.Kind.cut.args r r.deq)) r.mem
      o.ok (Resize.Kind.cut.args r o.deq) o.mem at run
    rw [show o.ok = true from accepted x] at run
    exact run,by intro h; contradiction⟩

private def grow (b : Bool) (c : Reserve.Worker p proc .reserve Value) :
    Summary (env (.grow b)) p (entry (env (.grow b)) proc (frame (.grow b) false)) 0 :=
  ⟨b,frame (.grow b) true,1,⟨c.cost.fixed,0⟩,false,fun x => by
    let r := x.val
    let i := Resize.more r
    let o := prepared r
    have run := c.executes i
    change Returns p r.policy c.cost.fixed (Machine.frame proc (Reserve.params r.deq i)) r.mem
      (Resize.reserve r).ok (Reserve.params (Resize.reserve r).deq i) (Resize.reserve r).mem at run
    have updates : (env (.grow b) x).slots (frame (.grow b) true) = Reserve.params o.deq i := by
      cases b
      · rw [show o.deq = r.deq from (refused r (accepted x)).1]; rfl
      · rfl
    rw [←grew x,accepted x,←updates] at run
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]; exact run,by intro h; contradiction⟩

private def worker [DecidableEq Instr] (p : Checked) (t : Path) : Summarize (env t) p :=
  fun proc f m => do
    if h : m = 0 ∧ f = frame t false then
      match t with
      | .cut =>
        let c ← Resize.raw? p proc .cut Value
        return h.1 ▸ h.2 ▸ cut c
      | .grow b =>
        let c ← Reserve.worker? p proc .reserve Value
        return h.1 ▸ h.2 ▸ grow b c
    none

private theorem larger (x : Ready t) :
    IR.Cmp.lt.eval x.val.deq.len.toUInt64 x.val.a = t.grows := by
  simpa using (cmp_lt x.val.valid.length x.val.a.toNat_lt).trans (grows x)
private theorem needed (x : Ready t) (h : t.grows) :
    x.val.a - x.val.deq.len.toUInt64 = (Resize.need x.val).toUInt64 := by
  have lt : x.val.deq.len < x.val.a.toNat := of_decide_eq_true ((grows x).trans h)
  simpa [Resize.need,Resize.target] using word_sub (Nat.le_of_lt lt)

private def reader [DecidableEq Instr] (p : Checked) (t : Path) : Reader (env t) p where
  worker := worker p t
  primitive op f m := (metric t).effect? op f m <|> structured? values op f m
  compare op a b := match op,a,b with
    | .lt,.ref .len,.ref .target => some ⟨t.grows,larger⟩
    | _,_,_ => none
  calculate op a b := match op,a,b with
    | .sub,.ref .target,.ref .len =>
      if h : t.grows then some ⟨.ref .need,fun x => needed x h⟩ else none
    | _,_,_ => none

def cases_ [DecidableEq Instr] (p : Checked) : Cases (spec false) Path Mark (Payload Mark Bool) p where
  all := [.cut,.grow false,.grow true]
  covers := by rintro (_ | ⟨_ | _⟩) <;> decide
  classify := classify
  world := env
  pattern := pattern
  meaning := meaning
  reader := reader p

end Open

def open? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) := (Open.cases_ p).certify? proc
end Vive.Core.Reference.Library.WordDeque.Producer
