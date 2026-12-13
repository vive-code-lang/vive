-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Acquire.Slots
import Vive.Core.Reference.Library.WordDeque.Metrics
import Vive.Core.Reference.Library.WordDeque.Wrap

/-! Read both the provider’s role result and the caller that observes
    and releases it. The role’s scalar fields consume no allocation. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Acquire
open Adapter

private def metrics : Image.Metrics (values (α:=α) (s:=s)) () α :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private theorem ordered (x : Input α s) : IR.Cmp.le.eval x.val.a x.val.b = s.ordered := by
  have h : decide (x.val.a.toNat ≤ x.val.b.toNat) = s.ordered := congrArg Case.ordered x.property
  simpa [h] using cmp_le x.val.a.toNat_lt x.val.b.toNat_lt

private theorem inside (x : Input α s) : IR.Cmp.le.eval x.val.b x.val.deq.len.toUInt64 = s.inside := by
  have h : decide (x.val.b.toNat ≤ x.val.deq.len) = s.inside := congrArg Case.inside x.property
  simpa [h] using cmp_le x.val.b.toNat_lt x.val.valid.length

private theorem size (x : Input α s) (ok : s.ordered) :
    x.val.b-x.val.a = (x.val.b.toNat-x.val.a.toNat).toUInt64 := by
  have h : decide (x.val.a.toNat ≤ x.val.b.toNat) = s.ordered := congrArg Case.ordered x.property
  simpa using word_sub (of_decide_eq_true (h.trans ok))

private theorem wrap (x : Input α s) (ok : s.ok .range) :
    DequeRead.wrapped (x.val.deq.head+x.val.a.toNat).toUInt64 x.val.deq.cap.toUInt64 =
      (x.val.deq.pos x.val.a.toNat).toUInt64 := by
  obtain ⟨le,bound⟩ := (eligible x .range).mpr ok
  exact x.val.valid.wrap _ (Nat.le_trans le (Nat.le_trans bound x.val.valid.bound))

private theorem inert (w : Window) (v : Ring α) (m : Memory) : Reference.release (w.token v) m = m := by
  simp [Window.token,Reference.release]

private theorem drop (x : Input α s) (q : Operation) (f : Frame) (src : f.object? i = some (token q)) :
    runOp policy ((env x).slots f) m (.drop i) = .ok ⟨true,(env x).slots (f.set! i .vacant),m⟩ := by
  have slot : liveAt ((env x).slots f) i = .ok ((q.window x.val).token x.val.deq) := by
    rw [←role x q]; exact (env x).held src
  simp only [runOp,slot,inert,Env.put,Env.value,bind,Except.bind,pure,Except.pure]

private def settle (q : Operation) (s : Case) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (α:=α) (s:=s)) op f m) :=
  match op with
  | .drop i =>
    if h : f.object? i = some (token q) then some ⟨true,f.set! i .vacant,m,fun x => drop x q f h⟩ else none
  | _ => none

private def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Case) : Reader (env (α:=α) (s:=s)) p where
  worker := if h : s.ok .range then Wrap.worker (.ref .sum) (.ref .cap) (.ref .pos) (fun x => wrap x h)
    else fun _ _ _ => none
  primitive op f m := settle q s op f m <|> metrics.effect? op f m <|> structured? values op f m
  compare op a b := match op,a,b with
    | .le,.ref .first,.ref .stop => some ⟨s.ordered,ordered⟩
    | .le,.ref .stop,.ref .len => some ⟨s.inside,inside⟩
    | _,_,_ => none
  calculate op a b := match op,a,b with
    | .sub,.ref .stop,.ref .first => if h : s.ordered then some ⟨.ref .count,fun x => size x h⟩ else none
    | .add,.ref .head,.ref .first => some ⟨.ref .sum,fun x => by
      change x.val.deq.head.toUInt64+x.val.a = (x.val.deq.head+x.val.a.toNat).toUInt64; simp⟩
    | _,_,_ => none

private def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) (raw : Bool) :
    Cases (q.spec (α:=α) raw) Case Mark (Payload Mark Unit) p where
  all := [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
  covers := by rintro ⟨_ | _,_ | _⟩ <;> decide
  classify := classify
  world _ := env
  pattern := pattern q raw
  meaning := meaning q raw
  reader := reader p q

def raw? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation)
    (α : Type := UInt64) [Resident α] : Option (Implementation (q.spec (α:=α) true) p proc) :=
  (cases_ p q true).certify? proc

def provider? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Provider p q proc) :=
  if h : proc.decl.args.map (fun s => (s.ty,s.live)) = q.formals then
    (raw? p proc q).map (Provider.mk h)
  else none

def observer? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Observer p q proc) :=
  ScalarCall.certify? (cases_ p q false) proc true q.arity

end Acquire

end Vive.Core.Reference.Library.WordDeque
