-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Swap.Primitives
import Vive.Core.Reference.Library.WordDeque.Arithmetic

/-! Check the pair of logical preflights, both circular positions and
    the selected sparse writes against the exchange specification. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Swap
open Adapter

variable {q : Operation} {s : Tags}
private theorem firstOK (x : Input α q s) : IR.Cmp.lt.eval x.val.a x.val.deq.len.toUInt64 = s.first := by
  simpa using (cmp_lt x.val.a.toNat_lt x.val.valid.length).trans x.indexed
private theorem secondOK (x : Input α .swap s) : IR.Cmp.lt.eval x.val.b x.val.deq.len.toUInt64 = s.second := by
  simpa using (cmp_lt x.val.b.toNat_lt x.val.valid.length).trans x.another
private theorem equal (x : Input α .swap s) : IR.Cmp.eq.eval x.val.a x.val.b = s.same := by
  simpa using (equals x.val.a.toNat_lt x.val.b.toNat_lt).trans x.same
private theorem endHead (x : Input α q s) (h : s.ok q) : IR.Cmp.eq.eval (x.val.deq.head+1).toUInt64 x.val.deq.cap.toUInt64 = s.wraps := by
  have inside := (Operation.indices (x.eligible.mpr h)).1
  have fit := x.val.valid.add (show 1 ≤ x.val.deq.cap by omega)
  exact (equals fit x.val.valid.word).trans x.wraps

private theorem firstWrap (h : s.ok q) (x : Input α q s) :
    DequeRead.wrapped (x.val.deq.head+first x.val).toUInt64 x.val.deq.cap.toUInt64 = (bucket x.val).toUInt64 :=
  x.val.valid.wrap _ (Nat.le_of_lt (Operation.indices (x.eligible.mpr h)).1)
private theorem secondWrap (h : s.ok q) (x : Input α q s) :
    DequeRead.wrapped (x.val.deq.head+q.second x.val).toUInt64 x.val.deq.cap.toUInt64 = (q.endpoint x.val).toUInt64 :=
  x.val.valid.wrap _ (Nat.le_of_lt (Operation.indices (x.eligible.mpr h)).2)
private def worker [DecidableEq Instr] (p : Checked) (q : Operation) (s : Tags) :
    Summarize (env (α:=α) (q:=q) (t:=s)) p := fun proc f m =>
  if h : s.ok q then
    Wrap.worker (.ref .sumA) (.ref .cap) (.ref .left) (firstWrap h) proc f m <|>
    Wrap.worker (.ref .sumB) (.ref .cap) (.ref .right) (secondWrap h) proc f m
  else none

private def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Tags) :
    Reader (env (α:=α) (q:=q) (t:=s)) p where
  worker := worker p q s
  primitive op f m := primitive q s op f m <|> metrics.effect? op f m <|> structured? values op f m
  compare op a b := match op,a,b with
    | .lt,.ref .a,.ref .len => some ⟨s.first,firstOK⟩
    | .lt,.ref .b,.ref .len => if h : q = .swap then some ⟨s.second,fun x => by subst q; exact secondOK x⟩ else none
    | .eq,.ref .a,.ref .b => if h : q = .swap then some ⟨s.same,fun x => by subst q; exact equal x⟩ else none
    | .eq,.ref .inc,.ref .cap => if h : s.ok q then some ⟨s.wraps,fun x => endHead x h⟩ else none
    | _,_,_ => none
  calculate op a b := match op,a,b with
    | .add,.ref .head,.ref .a => some ⟨.ref .sumA,fun x => by
      change x.val.deq.head.toUInt64+x.val.a=(x.val.deq.head+x.val.a.toNat).toUInt64; simp⟩
    | .add,.ref .head,.ref .b => some ⟨.ref .sumB,fun x => by
      change x.val.deq.head.toUInt64+(env x).scalar .b=(x.val.deq.head+q.second x.val).toUInt64
      rw [second x]; simp⟩
    | .add,.ref .head,.lit n => if h : n = 1 then some ⟨.ref .inc,fun _ => by subst n; exact (UInt64.ofNat_add ..).symm⟩ else none
    | .sub,.ref .len,.lit n =>
      if h : q = .remove .back ∧ s.ok q ∧ n = 1 then
        some ⟨.ref .b,fun x => by
          obtain ⟨rfl,ok,rfl⟩ := h
          have nz := (x.eligible.mpr ok).1
          exact word_sub (show 1 ≤ x.val.deq.len by omega)⟩
      else none
    | _,_,_ => none

private def both (f : Bool → List Tags) := f false ++ f true
def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) : Cases (q.spec (α:=α)) Tags Mark (Payload Mark State) p where
  all := both fun a => both fun b => both fun c => both fun d => [⟨a,b,c,d⟩]
  covers := by rintro ⟨_ | _,_ | _,_ | _,_ | _⟩ <;> decide
  classify := classify q
  world _ := env
  pattern := pattern α q
  meaning := meaning q
  reader := reader p q
def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  ScalarCall.certify? (cases_ p q) proc false q.arity

end Swap

end Vive.Core.Reference.Library.WordDeque
