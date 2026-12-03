-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Erase.Slots
import Vive.Core.Reference.Library.WordVector.Cursor.Truncate
import Vive.Core.Reference.Library.WordVector.Cursor.Finish

/-! Validate the selected removal before any cursor motion. Truncation
    and clear compose with the same proved disposal loop. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Erase
open Adapter

variable {q : Operation} {s : Bool} {f : Frame}

private def begin_ : Frame := #[.object .skipped,.vacant]
private def ended : Frame := #[.vacant,.object .finished]
private def finish (c : Cursor.Finish.Certificate proc) :
    Summary (env .remove (s := s)) p (entry (env .remove) proc begin_) m :=
  ⟨true,ended,m,⟨4,2⟩,false,fun x => by
    have run := c.finish (p := p) (policy := x.val.policy) (m := x.val.mem) (kept x.val) 1 (rest x.val)
    simp only [rest,Buffer.tail_length] at run
    rw [Nat.add_comm] at run
    exact run,by intro h; contradiction⟩

private def requested (q : Operation) (v : State) : Frame :=
  #[.object v,if q = .clear then lit 0 else reg .index]
private def truncate (c : Cursor.Truncate.Certificate proc) (h : q ≠ .remove) :
    Summary (env q (s := s)) p (entry (env q) proc (requested q .original)) m :=
  ⟨true,requested q .finished,m,⟨4,3⟩,false,fun x => by
    have run := c.truncate (p := p) (policy := x.val.policy) (m := x.val.mem) x.val.vec (q.pos x.val)
    rw [Nat.add_comm] at run
    cases q <;> first | contradiction | exact run,by intro no; contradiction⟩

private def worker [DecidableEq Instr] (p : Checked) (q : Operation) (s : Bool) :
    Summarize (env q (s := s)) p := fun proc f _ => do
  if h : q = .remove ∧ f = begin_ then
    let c ← Cursor.Finish.certify? proc
    return h.1 ▸ h.2 ▸ finish c.down
  if h : q ≠ .remove ∧ f = requested q .original then
    let c ← Cursor.Truncate.certify? proc
    return h.2 ▸ truncate c.down h.1
  none

private theorem validIndex (x : Input s) : IR.Cmp.lt.eval x.val.a x.val.vec.len.toUInt64 = s := by
  have h : decide (x.val.a.toNat < x.val.vec.len) = s := x.property
  simpa [h] using cmp_lt x.val.a.toNat_lt x.val.valid.length

private theorem original (x : Input s) (src : f.object? i = some .original) :
    liveAt ((env q x).slots f) i = .ok x.val.vec.owner := (env q x).held src

private theorem opened (x : Input true) (src : f.object? i = some .original) (arg : f.number? a = some (.ref .index)) :
    let e := env q x
    runOp policy (e.slots f) m (.compactOpen j i a) = .ok ⟨true,e.slots ((f.set! i .vacant).set! j (.object .started)),m⟩ := by
  have ok : x.val.a.toNat < x.val.vec.len := of_decide_eq_true x.property
  have a : readArg ((env q x).slots f) a = .ok x.val.a := (env q x).arg arg
  dsimp only
  rw [Cursor.begin_ (original x src) a,if_pos (Nat.le_of_lt ok),Env.put,Env.put]; rfl

private theorem skipped (x : Input true) (src : f.object? i = some .started) :
    let e := env q x
    runOp policy (e.slots f) m (.compactNext i j) = .ok ⟨true,e.slots ((f.set! i (.object .skipped)).set! j (reg .item)),m⟩ := by
  have ok : x.val.a.toNat < x.val.vec.len := of_decide_eq_true x.property
  have c : liveAt ((env q x).slots f) i = .ok (Cursor.start x.val.vec x.val.a.toNat) := (env q x).held src
  rw [Cursor.start,Buffer.tail_live ok] at c
  dsimp only
  rw [Cursor.take c,Env.put,Env.put]; rfl

private def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Bool) :
    Reader (env q (s := s)) p where
  worker := worker p q s
  compare op a b := match op,a,b with
    | .lt,.ref .index,.ref .len => some ⟨s,validIndex⟩
    | _,_,_ => none
  primitive op f m := match s,op with
    | _,.len dst src =>
      if h : f.object? src = some .original then
        some ⟨true,f.set! dst (reg .len),m,fun x => by
          have a : Buffer.Holds ((env q x).slots f) src x.val.vec := .inl (original x h)
          dsimp only; rw [a.len_op,Env.put]; rfl⟩ else none
    | true,.compactOpen j i a =>
      if h : f.object? i = some .original ∧ f.number? a = some (.ref .index) then
        some ⟨true,(f.set! i .vacant).set! j (.object .started),m,fun x => opened x h.1 h.2⟩ else none
    | true,.compactNext i j =>
      if h : f.object? i = some .started then
        some ⟨true,(f.set! i (.object .skipped)).set! j (reg .item),m,fun x => skipped x h⟩ else none
    | _,_ => none

private def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) : Cases q.spec Bool Mark State p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify := eligible
  world _ := env q
  pattern := pattern q
  meaning := meaning q
  reader := reader p q

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  Mutation.certify? (cases_ p q) proc q.arity

end Erase

end Vive.Core.Reference.Library.WordVector
