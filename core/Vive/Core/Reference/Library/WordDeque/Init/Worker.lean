-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Init.Round
import Vive.Core.Reference.Library.Body

/-! Check the initial loop and allocation across all 64 powers of two
    against the minimum-capacity specification. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Init
open Adapter

namespace Round
private def target : Phase → Option (Number Mark × Bool)
  | .start true => some (.lit 0,true)
  | .search (.issue b) => some (.ref .size,b)
  | _ => none

private theorem spec (x : Input k) (h : target k = some (arg,b)) :
    ((env x).number arg).toNat = x.val.current k ∧ (x.val.r.alloc (x.val.current k)).1 = b := by
  cases k with
  | start z => cases z <;> first | contradiction | (cases h; exact ⟨rfl,rfl⟩)
  | search e =>
    cases e <;> first | contradiction | (cases h; exact ⟨UInt64.toNat_ofNat_of_lt' x.val.fit,(Point.issue x.property).2⟩)

private theorem allocate (x : Input k) (f : Frame) (takes : f.number? a = some n)
    (t : target k = some (n,b)) :
    runOp x.val.r.policy ((env x).slots f) x.val.r.mem (.sinit i a) =
      .ok ⟨b,(env x).slots (if b then f.set! i (.object (.atom ())) else f),(env x).memory 1⟩ := by
  obtain ⟨capacity,grant⟩ := spec x t
  unfold Request.alloc at grant
  simp only [runOp,(env x).arg takes,capacity,grant,bind,Except.bind,pure,Except.pure]
  cases b
  · rfl
  · simp only [↓reduceIte,Env.put]
    have cells : (Ring.empty (x.val.current k)).image.cells = Array.replicate (x.val.current k) none := by
      rw [Ring.empty_image,Image.empty_cells]
    rw [←cells]; rfl

private theorem zero (x : Input (.start b)) : IR.Cmp.eq.eval x.val.r.capacity 0 = b := by
  have h : decide (x.val.r.capacity.toNat = 0) = b := x.property
  apply Bool.eq_iff_iff.mpr
  simpa [IR.Cmp.eval,← UInt64.toNat_inj] using (Bool.eq_iff_iff.mp h)

private def issue : Event → Bool | .issue _ => true | _ => false
private theorem short (x : Input (.search e)) :
    IR.Cmp.lt.eval x.val.size.toUInt64 x.val.r.capacity = !issue e := by
  have h := cmp_lt x.val.fit x.val.r.capacity.toNat_lt
  have eq : decide x.val.enough = issue e := by
    cases e with
    | issue b => exact decide_eq_true (Point.issue x.property).1
    | stop => exact decide_eq_false (Point.stopped x.property).1
    | double => exact decide_eq_false (Point.twice x.property).1
  simpa [←eq,←decide_not,Point.enough,Nat.not_le] using h

private theorem doubled (x : Input (.search e)) (test : issue e = false) :
    IR.Cmp.le.eval x.val.size.toUInt64 9223372036854775807 = decide (e = .double) := by
  have h : IR.Cmp.le.eval x.val.size.toUInt64 9223372036854775807 = decide (x.val.level < 63) := by
    have eq := cmp_le x.val.fit (show 9223372036854775807 < 2^64 by decide)
    simpa only [Point.can_double] using eq
  rw [h]
  cases e with
  | issue _ => contradiction
  | stop => simp [(Point.stopped x.property).2]
  | double => simp [(Point.twice x.property).2]

private def reader (p : Checked) (s : Phase) : Reader (env (k := s)) p where
  compare op a b := match s,op,a,b with
    | .start z,.eq,.ref .cap,.lit n => if h : n = 0 then some ⟨z,fun x => by subst n; exact zero x⟩ else none
    | .search e,.lt,.ref .size,.ref .cap => some ⟨!issue e,short⟩
    | .search e,.le,.ref .size,.lit n =>
      if h : n = 9223372036854775807 ∧ issue e = false then
        some ⟨decide (e = .double),fun x => by obtain ⟨rfl,v⟩ := h; exact doubled x v⟩ else none
    | _,_,_,_ => none
  calculate op a b := match op,a,b with
    | .add,.ref .size,.ref .size =>
      some ⟨.ref .bigger,fun x => by
        change (2^x.val.level).toUInt64+(2^x.val.level).toUInt64 = (2^(x.val.level+1)).toUInt64
        rw [Nat.pow_succ,show 2^x.val.level*2 = 2^x.val.level+2^x.val.level by omega]; simp⟩
    | _,_,_ => none
  primitive op f m := match op,m with
    | .sinit i a,0 =>
      match h : target s with
      | some (n,b) =>
        if t : f.number? a = some n then
          some ⟨b,if b then f.set! i (.object (.atom ())) else f,1,fun x => allocate x f t h⟩ else none
      | none => none
    | op,m => structured? values op f m

private def checker (p : Checked) : Flow.Check scheme p := ⟨Phase.all,Phase.covers,reader p,sound⟩

structure Certificate (p : Checked) (q : CheckedProc) where
  vacant : VacantLocals q 3
  proof : Flow.Proof scheme.invariant p q
def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) :=
  if h : VacantLocals q 3 then ((checker p).certify? q).map (Certificate.mk h) else none

def args (r : Request) := #[none,word r.capacity]
def output (r : Request) := #[r.result.map Ring.owner,word r.capacity]
theorem Certificate.creates (c : Certificate p q) (r : Request) :
    Returns p r.policy (c.proof.rate*65) (Machine.frame q (args r)) r.mem r.result.isSome (output r) r.final := by
  rw [Machine.frame,entry_vacant_locals c.vacant]
  exact c.proof.runs ⟨_,begin_ r⟩
end Round

end Init

end Vive.Core.Reference.Library.WordDeque
