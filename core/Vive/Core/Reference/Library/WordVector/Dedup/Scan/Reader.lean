-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Dedup.Scan.Scheme

/-! The two paths use the same checked cell read and word comparison.
    A match returns the index of the prior word, including index zero. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Dedup
open Adapter

namespace Scan

private def index : Phase → Number Mark | .start _ => .lit 0 | .scan .. => .ref .pos
private def item : Phase → Mark | .start _ => .prior | .scan .. => .next
private def exists_ : Phase → Bool | .start b => b | .scan _ e => decide (e ≠ .stop)
private def atWord (x : Input k) := match k with | .start _ => x.val | .scan .. => x.val.next

private theorem found (x : Input k) : (atWord x).live ↔ exists_ k := by
  cases k with
  | start b =>
    have h : decide x.val.live = b := x.property.2
    exact ⟨fun p => h.symm.trans (decide_eq_true p),fun p => of_decide_eq_true (h.trans p)⟩
  | scan hand event =>
    cases event
    · simp [atWord,exists_,stopped x]
    · simp [atWord,exists_,(equal x).1]
    · simp [atWord,exists_,(distinct x).1]

private theorem pos (x : Input k) : ((env x).number (index k)).toNat = (atWord x).i := by
  cases k with
  | start _ => exact x.property.1.symm
  | scan side event =>
    have lt : x.val.i < x.val.vec.len := x.property.1
    have fit : x.val.vec.len < 2^64 := x.val.r.valid.length
    exact UInt64.toNat_ofNat_of_lt' (show x.val.i+1 < 2^64 by omega)

private theorem readAt (x : Input k) :
    x.val.vec.items[((env x).number (index k)).toNat]? = if exists_ k then some ((env x).scalar (item k)) else none := by
  rw [pos]
  have same : (atWord x).vec = x.val.vec := by cases k <;> rfl
  have value : (env x).scalar (item k) = (atWord x).prior := by cases k <;> rfl
  rw [value,←same]
  by_cases inside : exists_ k
  · have h : (atWord x).i < (atWord x).vec.items.size := (found x).mpr inside
    simp [inside,Point.prior,Buffer.get,h,getElem!_pos (atWord x).vec.items (atWord x).i h]
  · have h : ¬(atWord x).i < (atWord x).vec.items.size := fun e => inside ((found x).mp e)
    simp [inside,h]

private theorem borrow (x : Input k) (f : Frame) (src : f.object? i = some (.atom ()))
    (arg : f.number? a = some (index k)) :
    runOp policy ((env x).slots f) m (.borrowCell j i a) =
      .ok ⟨exists_ k,(env x).slots (if exists_ k then f.set! j (loan (item k)) else f),m⟩ := by
  have view_ : Buffer.Holds ((env x).slots f) i x.val.vec := .inr ((env x).held src)
  rw [view_.borrow ((env x).arg arg),readAt]
  cases exists_ k <;> simp only [Bool.false_eq_true,↓reduceIte,Env.put] <;> rfl

private def same : Phase → Option Bool | .scan _ .equal => some true | .scan _ .distinct => some false | _ => none
private theorem compares (x : Input k) (s : same k = some b) : IR.Cmp.eq.eval x.val.prior x.val.next.prior = b := by
  cases k with
  | start _ => contradiction
  | scan hand event =>
    cases event
    · contradiction
    · cases s; simp [IR.Cmp.eval,(equal x).2]
    · cases s; simp [IR.Cmp.eval,(distinct x).2]

private def reader (p : Checked) (k : Phase) : Reader (env (k := k)) p where
  primitive op f m := match op with
    | .borrowCell j i a =>
      if h : f.object? i = some (.atom ()) ∧ f.number? a = some (index k) then
        some ⟨exists_ k,if exists_ k then f.set! j (loan (item k)) else f,m,fun x => borrow x f h.1 h.2⟩ else none
    | op => structured? values op f m
  compare op a b := match op,a,b with
    | .eq,.ref .prior,.ref .next =>
      match h : same k with | some ok => some ⟨ok,fun x => compares x h⟩ | none => none
    | _,_,_ => none
  calculate op a b := match op,a,b with
    | .add,.ref .pos,.lit n =>
      if e : n = 1 then some ⟨.ref .inc,fun x => by
        subst n; change x.val.next.i.toUInt64+1 = (x.val.next.i+1).toUInt64; simp⟩ else none
    | .sub,.ref .pos,.lit n =>
      if e : n = 1 then some ⟨.ref .index,fun x => by
        subst n; change (x.val.i+1).toUInt64-1 = x.val.i.toUInt64; simp⟩ else none
    | _,_,_ => none

private def check (p : Checked) : Flow.Check scheme p := ⟨Phase.all,Phase.covers,reader p,sound⟩

structure Certificate (p : Checked) (q : CheckedProc) where
  vacant : VacantLocals q 4
  proof : Flow.Proof scheme.invariant p q

def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) :=
  if h : VacantLocals q 4 then ((check p).certify? q).map (Certificate.mk h) else none

theorem Certificate.finds (c : Certificate p q) (r : Request) :
    Returns p r.policy (c.proof.rate*(r.vec.len+1)) (Machine.frame q (args r.vec)) r.mem (find r.vec).isSome
      (output r.vec (find r.vec)) r.mem := by
  rw [Machine.frame,entry_vacant_locals c.vacant,←Point.answer_start r]
  exact c.proof.runs ⟨_,begin_ r⟩

end Scan

end Dedup

end Vive.Core.Reference.Library.WordVector
