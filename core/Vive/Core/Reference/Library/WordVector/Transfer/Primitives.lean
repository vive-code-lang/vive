-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Transfer.Slots
import Vive.Core.Reference.Library.Body

/-! Check the scalar preflight, allocation of a split receiver and
    opening of the donor cursor at the validated position. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Transfer
open Adapter

variable {q : Operation} {s : Label} {f : Frame}

private theorem source (x : Input q s) (h : f.object? i = some (.atom .source)) :
    liveAt ((env x).slots f) i = .ok x.val.source.owner := (env x).held h

private def cut : Operation → Number Mark | .append => .lit 0 | .splitOff => .ref .cut
private theorem index (x : Input q s) (h : f.number? a = some (cut q)) :
    readArg ((env x).slots f) a = .ok x.val.index := by
  rw [(env x).arg h]; cases q <;> rfl

private theorem start (x : Input q s) (src : f.object? i = some (.atom .source))
    (arg : f.number? a = some (cut q)) (h : s.ready) :
    runOp policy ((env x).slots f) m (.compactOpen j i a) =
      .ok ⟨true,(env x).slots ((f.set! i .vacant).set! j (obj .cursor)),m⟩ := by
  have ok := x.val.within (x.ready.trans h)
  rw [Cursor.begin_ (source x src) (index x arg),if_pos ok,Env.put,Env.put]; rfl

private theorem init (x : Input .splitOff s) (arg : f.number? a = some (.ref .count)) :
    runOp x.val.policy ((env x).slots f) x.val.mem (.init i a) =
      .ok ⟨s.acquired,(env x).slots (if s.acquired then f.set! i (obj .reserved) else f),x.val.acquire.mem⟩ := by
  have n : readArg ((env x).slots f) a = .ok x.val.units.toUInt64 := (env x).arg arg
  have ok : (Reference.request x.val.policy x.val.mem x.val.units).1 = s.acquired := x.ok
  simp only [runOp,n,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' x.val.fits,ok]
  cases s.acquired <;> simp only [Bool.false_eq_true,↓reduceIte,Env.put] <;> rfl

def primitive (q : Operation) (s : Label) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (q := q) (s := s)) op f m) :=
  match op,m with
  | .len dst src,m =>
    if h : f.object? src = some (.atom .source) then
      some ⟨true,f.set! dst (reg .len),m,fun x => by
        have a : Buffer.Holds ((env x).slots f) src x.val.source := .inl (source x h)
        dsimp only; rw [a.len_op,Env.put]; rfl⟩ else none
  | .init i a,0 =>
    if h : q = .splitOff ∧ f.number? a = some (.ref .count) then
      some ⟨s.acquired,if s.acquired then f.set! i (obj .reserved) else f,1,fun x => by
        obtain ⟨rfl,arg⟩ := h; exact init x arg⟩ else none
  | .compactOpen j i a,1 =>
    if h : s.ready ∧ f.object? i = some (.atom .source) ∧ f.number? a = some (cut q) then
      some ⟨true,(f.set! i .vacant).set! j (obj .cursor),1,fun x => start x h.2.1 h.2.2 h.1⟩ else none
  | op,m => structured? values op f m

theorem empty (x : Input .append s) : IR.Cmp.eq.eval x.val.source.len.toUInt64 0 = !s.ready := by
  have h : decide (x.val.source.len ≠ 0) = s.ready := x.ready
  rw [←h]
  apply Bool.eq_iff_iff.mpr
  simp [IR.Cmp.eval,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' x.val.valid.length]

theorem within (x : Input .splitOff s) : IR.Cmp.le.eval x.val.index x.val.source.len.toUInt64 = s.ready := by
  have h : decide (x.val.index.toNat ≤ x.val.source.len) = s.ready := x.ready
  simpa [h] using cmp_le x.val.index.toNat_lt x.val.valid.length

theorem count (x : Input q s) (h : s.ready) :
    IR.Bin.sub.eval x.val.source.len.toUInt64 x.val.index = x.val.units.toUInt64 := by
  have := word_sub (x.val.within (x.ready.trans h))
  simpa [IR.Bin.eval,Request.units] using this

end Transfer

end Vive.Core.Reference.Library.WordVector
