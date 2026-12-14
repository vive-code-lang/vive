-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Pop.Slots
import Vive.Core.Reference.Library.WordDeque.Metrics
import Vive.Core.Reference.Library.WordDeque.Arithmetic

/-! Read a physical endpoint and close the gap by updating the head
    or shortening the tail. Every successful take has an occupied
    source and the packed result is a valid ring. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Pop
open Adapter

private def metrics (q : Operation) : Image.Metrics (values (α:=α) q (s := s)) .source α :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private theorem empty (x : Input α s) : IR.Cmp.eq.eval x.val.deq.len.toUInt64 0 = !s.ok := by
  rw [isZero x.val.valid.length]
  cases s with
  | empty => exact decide_eq_true (zero x)
  | live b => exact decide_eq_false (nz x).1

private theorem last (x : Input α (.live w)) : IR.Cmp.eq.eval (x.val.deq.head+1).toUInt64 x.val.deq.cap.toUInt64 = w := by
  have ok := (nz x).1
  have bound := x.val.valid.bound
  have fit := x.val.valid.add (show 1 ≤ x.val.deq.cap by omega)
  exact (equals fit x.val.valid.word).trans (nz x).2

private theorem wrap (x : Input α s) :
    DequeRead.wrapped (x.val.deq.head+x.val.deq.last).toUInt64 x.val.deq.cap.toUInt64 = (x.val.deq.pos x.val.deq.last).toUInt64 :=
  x.val.valid.wrap _ (Nat.le_trans (Nat.sub_le ..) x.val.valid.bound)

private def idx : Side → Mark | .front => .head | .back => .bucket
private theorem pos (x : Input α s) (q : Operation) :
    (env q x).scalar (idx q.side) = (x.val.deq.pos (x.val.deq.endIndex q.side)).toUInt64 := by
  rcases q with ⟨k,_ | _⟩
  · exact congrArg Nat.toUInt64 x.val.valid.pos_zero.symm
  · rfl

private def removed (α : Type) [Resident α] (f : Frame) (i j) := (f.set! i (.object (.atom .target))).set! j (item α)
private theorem take (x : Input α (.live w)) (q : Operation) (f : Frame) (src : Image.located f i .source)
    (a : f.number? arg = some (.ref (idx q.side))) :
    runOp policy ((env q x).slots f) m (.stake i arg j) = .ok ⟨true,(env q x).slots (removed α f i j),m⟩ := by
  have live := (nz x).1
  have v := x.val.valid
  let n := x.val.deq.endIndex q.side
  let slot := x.val.deq.pos n
  have lt : n < x.val.deq.len := Ring.end_live live q.side
  have bound : n < x.val.deq.cap := Nat.lt_of_lt_of_le lt v.bound
  have h : Image.Holds ((env q x).slots f) i x.val.deq.image := (metrics q).holds x src
  have off : readArg ((env q x).slots f) arg = .ok slot.toUInt64 := by
    have a_ := (env q x).arg a
    change readArg _ _ = .ok ((env q x).scalar _) at a_
    rw [pos x q] at a_; exact a_
  have addr : Image.Address ((env q x).slots f) arg slot := ⟨_,off,v.physical_word bound⟩
  rw [h.take addr (v.position bound) (v.live lt),v.popped live q.side,removed,Env.put,Env.put,item_value]; rfl

private def special (q : Operation) (s : Case) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (α:=α) q (s := s)) op f m) := match s,op with
  | .live _,.stake i a j =>
    if h : Image.located f i .source ∧ f.number? a = some (.ref (idx q.side)) then
      some ⟨true,removed α f i j,m,fun x => take x q f h.1 h.2⟩ else none
  | _,_ => none

private def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Case) : Reader (env (α:=α) q (s := s)) p where
  worker := Wrap.worker (.ref .sum) (.ref .cap) (.ref .bucket) wrap
  primitive op f m := special q s op f m <|> (metrics q).effect? op f m <|> structured? (values q) op f m
  compare op a b := match s,op,a,b with
    | s,.eq,.ref .len,.lit n => if h : n = 0 then some ⟨!s.ok,fun x => by subst n; exact empty x⟩ else none
    | .live b,.eq,.ref .inc,.ref .cap => some ⟨b,last⟩
    | _,_,_,_ => none
  calculate op a b := match s,op,a,b with
    | .live _,.sub,.ref .len,.lit n =>
      if h : n = 1 then some ⟨.ref .last,fun x => by subst n; exact word_sub (Nat.pos_of_ne_zero (nz x).1)⟩ else none
    | _,.add,.ref .head,.lit n => if h : n = 1 then some ⟨.ref .inc,fun _ => by subst n; exact (UInt64.ofNat_add ..).symm⟩ else none
    | _,.add,.ref .head,.ref .last => some ⟨.ref .sum,fun _ => (UInt64.ofNat_add ..).symm⟩
    | _,_,_,_ => none

def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) : Cases (q.raw (α:=α)) Case Mark (Payload Mark Location) p where
  all := [.empty,.live false,.live true]
  covers := by rintro (_ | ⟨_ | _⟩) <;> decide
  classify := classify
  world _ := env q
  pattern := pattern α q
  meaning := meaning q
  reader := reader p q

def read? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation)
    (f : Option Collection.Dense.Edit.Format) : Option (Implementation (q.spec (α:=α) f) p proc) :=
  let paths := cases_ (α:=α) p q
  match f with
  | none => paths.certify? proc
  | some form => form.read? paths (fun _ _ => ⟨_,rfl⟩) proc

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  if h : proc.decl.args.map (fun x => (x.ty,x.live)) = Adapter.formals q.kind.ty 0 then
    (read? p proc q (some .pair)).map (Certificate.mk h)
  else none

end Pop

end Vive.Core.Reference.Library.WordDeque
