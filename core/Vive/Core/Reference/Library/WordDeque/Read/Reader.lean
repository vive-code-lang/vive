-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Read.Model
import Vive.Core.Reference.Library.WordDeque.Metrics
import Vive.Core.Reference.Library.WordDeque.Wrap

/-! Check the selected owner-view chain, including wrapping, resident
    borrowing, copying the result and closing all temporary references. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Read
open Adapter

private def metrics : Image.Metrics (values (α:=α) (s := s)) false α :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private theorem inside (x : Input α true) : x.val.a.toNat < x.val.deq.len := of_decide_eq_true x.property

private theorem index (x : Input α s) : IR.Cmp.lt.eval x.val.a x.val.deq.len.toUInt64 = s := by
  have h : decide (x.val.a.toNat < x.val.deq.len) = s := x.property
  simpa [h] using cmp_lt x.val.a.toNat_lt x.val.valid.length

private theorem borrow (x : Input α true) (f : Frame) (src : Image.located f i false) (arg : f.number? a = some (.ref .bucket)) :
    runOp policy ((env x).slots f) m (.borrowCell j i a) = .ok ⟨true,(env x).slots (f.set! j (loan α)),m⟩ := by
  have view : Image.Holds ((env x).slots f) i x.val.deq.image := metrics.holds x src
  have offset : readArg ((env x).slots f) a = .ok (x.val.deq.pos x.val.a.toNat).toUInt64 := (env x).arg arg
  rw [x.val.valid.borrow (inside x) view offset,Env.put,loaned]

private theorem drop (x : Input α s) (f : Frame) (src : f.object? i = some owner) :
    runOp policy ((env x).slots f) x.val.mem (.drop i) = .ok ⟨true,(env x).slots (f.set! i .vacant),Reference.release x.val.deq.owner x.val.mem⟩ := by
  have deq : liveAt ((env x).slots f) i = .ok x.val.deq.owner := (env x).held src
  simp only [runOp,deq,Env.put,Env.value,bind,Except.bind,pure,Except.pure]

private def special (s : Bool) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (α:=α) (s := s)) op f m) :=
  match s,op,m with
  | true,.borrowCell j i a,m =>
    if h : Image.located f i false ∧ f.number? a = some (.ref .bucket) then
      some ⟨true,f.set! j (loan α),m,fun x => borrow x f h.1 h.2⟩ else none
  | _,.drop i,0 =>
    if h : f.object? i = some owner then some ⟨true,f.set! i .vacant,1,fun x => drop x f h⟩ else none
  | _,_,_ => none

private def worker [DecidableEq Instr] (p : Checked) : (s : Bool) → Summarize (env (α:=α) (s := s)) p
  | true => Wrap.worker (.ref .sum) (.ref .cap) (.ref .bucket) fun x =>
      x.val.valid.wrap _ (Nat.le_trans (Nat.le_of_lt (inside x)) x.val.valid.bound)
  | false => fun _ _ _ => none

def reader [DecidableEq Instr] (p : Checked) (s : Bool) : Reader (env (α:=α) (s := s)) p where
  worker := worker p s
  primitive op f m := special s op f m <|> metrics.effect? op f m <|> structured? values op f m
  compare op a b := match op,a,b with
    | .lt,.ref .index,.ref .len => some ⟨s,index⟩
    | _,_,_ => none
  calculate op a b := match op,a,b with
    | .add,.ref .head,.ref .index => some ⟨.ref .sum,fun x => by
      change x.val.deq.head.toUInt64+x.val.a = (x.val.deq.head+x.val.a.toNat).toUInt64; simp⟩
    | _,_,_ => none

def cases_ [DecidableEq Instr] (p : Checked) (q : Query) : Cases q.spec Bool Mark (Payload Mark Bool) p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify := hit
  world _ := env
  pattern := pattern q
  meaning := meaning q
  reader := reader p

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Query) : Option (Certificate p proc q) :=
  ScalarCall.certify? (cases_ p q) proc q.shared q.arity

end Read

end Vive.Core.Reference.Library.WordDeque
