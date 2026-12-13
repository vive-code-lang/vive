-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Iter.Slots
import Vive.Core.Reference.Library.WordDeque.Metrics
import Vive.Core.Reference.Library.WordDeque.Wrap

/-! Validate the exact ring read, temporary resident reference, advance
    or retreat of the packed window, and scalar result publication. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Iter
open Adapter

private def metrics : Image.Metrics (values (α:=α) (s:=s)) .ring α :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private theorem empty (x : Input α s) : IR.Cmp.eq.eval x.val.length.toUInt64 0 = !s.live := by
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' x.val.fits]
  cases s with
  | exhausted =>
    have no := exhausted x
    have z : x.val.length = 0 := by unfold Request.length Window.left Request.live at *; omega
    simp [z,Case.live]
  | active wrap =>
    have z := Request.yes (eligible x).1
    simp [Case.live]; omega

private theorem last (x : Input α (.active w)) : IR.Cmp.eq.eval (x.val.front+1).toUInt64 x.val.deq.cap.toUInt64 = w := by
  obtain ⟨has,w_⟩ := eligible x
  have fit := x.val.valid.word
  have front := Request.front_lt has
  have inside : x.val.front+1 < 2^64 := by omega
  apply Bool.eq_iff_iff.mpr
  simpa only [IR.Cmp.eval,beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' inside,UInt64.toNat_ofNat_of_lt' fit,
    Request.wraps] using Bool.eq_iff_iff.mp w_

private theorem wrap (x : Input α (.active w)) :
    DequeRead.wrapped (x.val.front+(x.val.length-1)).toUInt64 x.val.deq.cap.toUInt64 = x.val.back.toUInt64 := by
  have ok := (eligible x).1
  have a := Request.front_lt ok
  have b := Nat.le_trans x.val.size x.val.valid.bound
  have fit := x.val.valid.fits
  rw [wrapped (by omega) x.val.valid.word,Request.offset ok]

private def source : Bool → Mark | false => .front | true => .back
private theorem borrow (x : Input α (.active w)) (f : Frame) (src : Image.located f i .ring)
    (offset : f.number? a = some (.ref (source back_))) :
    runOp policy ((env x).slots f) m (.borrowCell j i a) =
      .ok ⟨true,(env x).slots (f.set! j (loan α back_)),m⟩ := by
  have h : Image.Holds ((env x).slots f) i x.val.deq.image := metrics.holds x src
  have ok := (eligible x).1
  cases back_
  · have pos : readArg ((env x).slots f) a = .ok (x.val.deq.pos x.val.window.first).toUInt64 := (env x).arg offset
    have item_ : (env x).value (loan α false) = some (.reference (Resident.value (x.val.deq.get x.val.window.first))) :=
      Resident.loaned (values x) _ rfl rfl
    rw [x.val.valid.borrow (x.val.inside.first_live ok) h pos,Env.put,item_]
  · have pos : readArg ((env x).slots f) a = .ok (x.val.deq.pos x.val.window.last).toUInt64 := (env x).arg offset
    have item_ : (env x).value (loan α true) = some (.reference (Resident.value (x.val.deq.get x.val.window.last))) :=
      Resident.loaned (values x) _ rfl rfl
    rw [x.val.valid.borrow (x.val.inside.last_live ok) h pos,Env.put,item_]

private def special (s : Case) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (α:=α) (s:=s)) op f m) :=
  match s,op with
  | .active _,.borrowCell j i a => do
    let side := f.number? a = some (.ref .back)
    let b := decide side
    if h : Image.located f i .ring ∧ f.number? a = some (.ref (source b)) then
      return ⟨true,f.set! j (loan α b),m,fun x => borrow x f h.1 h.2⟩
    none
  | _,_ => none

private def worker [DecidableEq Instr] (p : Checked) : (s : Case) → Summarize (env (α:=α) (s:=s)) p
  | .active _ => Wrap.worker (.ref .sum) (.ref .cap) (.ref .back) wrap
  | .exhausted => fun _ _ _ => none

private def reader [DecidableEq Instr] (p : Checked) (s : Case) : Reader (env (α:=α) (s:=s)) p where
  worker := worker p s
  primitive op f m := special s op f m <|> structured? values op f m
  compare op a b := match s,op,a,b with
    | s,.eq,.ref .count,.lit n => if h : n = 0 then some ⟨!s.live,fun x => by subst n; exact empty x⟩ else none
    | .active w,.eq,.ref .inc,.ref .cap => some ⟨w,last⟩
    | _,_,_,_ => none
  calculate op a b := match s,op,a,b with
    | .active _,.sub,.ref .count,.lit n =>
      if h : n = 1 then some ⟨.ref .rem,fun x => by subst n; exact word_sub (Request.yes (eligible x).1)⟩ else none
    | _,.add,.ref .front,.lit n =>
      if h : n = 1 then some ⟨.ref .inc,fun x => by subst n; exact (UInt64.ofNat_add ..).symm⟩ else none
    | _,.add,.ref .front,.ref .rem => some ⟨.ref .sum,fun _ => (UInt64.ofNat_add ..).symm⟩
    | _,_,_,_ => none

def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) : Cases (q.spec (α:=α)) Case Mark (Payload Mark State) p where
  all := [.exhausted,.active false,.active true]
  covers := by rintro (_ | ⟨_ | _⟩) <;> decide
  classify := classify
  world _ := env
  pattern := pattern α q
  meaning := meaning q
  reader := reader p

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  if h : proc.decl.args.map (fun x => (x.ty,x.live)) = formals then
    ((cases_ p q).certify? proc).map (Certificate.mk h)
  else none

end Iter

end Vive.Core.Reference.Library.WordDeque
