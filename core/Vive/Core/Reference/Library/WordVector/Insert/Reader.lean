-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Insert.Slots
import Vive.Core.Reference.Library.WordVector.Insert.Reserved
import Vive.Core.Reference.Library.WordVector.Capacity.Reader

/-! Check the caller’s scalar snapshots, the preflight before allocation
    and the private reserved insertion into the grown vector. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Insert
open Adapter

variable {s : Label} {q : Operation} {f : Frame}
private def need : Frame := #[.object .original]
private def obtainedRoom : Frame := #[.object .grown]
private def ready : Frame := #[.object .grown,reg .first,reg .second]
private def obtained : Frame := #[.object .done,reg .first,.vacant]

private def allocate (c : Capacity.Worker p proc .room) :
    Summary (env q (s := s)) p (entry (env q) proc need) 0 :=
  ⟨s.ok,obtainedRoom,1,⟨c.cost.fixed,0⟩,false,fun x => by
    rw [←x.ok]
    have run := c.executes x.val
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]
    exact run,by intro h; contradiction⟩

private def execute (c : Reserved.Certificate proc) (valid : s.at_) (ok : s.ok) :
    Summary (env .insert (s := s)) p (entry (env .insert) proc ready) 1 :=
  ⟨true,obtained,1,⟨8,4⟩,false,fun x => by
    have b := (Capacity.Operation.room.preserves x.val).valid
    have idx : x.val.a.toNat ≤ (room x.val).vec.len := by
      rw [size]; exact of_decide_eq_true (x.index.trans valid)
    have enough := spare (x.ok.trans ok)
    have run := c.inserts (p := p) (policy := x.val.policy) (m := (room x.val).mem) (x := x.val.b) b idx enough
    rw [size,Nat.add_comm] at run
    exact run,by intro h; contradiction⟩

private def worker [DecidableEq Instr] (p : Checked) (q : Operation) (s : Label) :
    Summarize (env q (s := s)) p := fun proc f m => do
  if h : f = need ∧ m = 0 then
    let c ← Capacity.worker? p proc .room
    return h.1 ▸ h.2 ▸ allocate c
  if h : f = ready ∧ m = 1 ∧ q = .insert ∧ s.at_ ∧ s.ok then
    let c ← Reserved.certify? proc
    return h.1 ▸ h.2.1 ▸ h.2.2.1 ▸ execute c.down h.2.2.2.1 h.2.2.2.2
  none

private theorem put (x : Input s) (ok : s.ok) (src : f.object? i = some .grown) (arg : f[j]? = some (reg .first)) :
    let e := env .push x
    runOp policy (e.slots f) m (.put i j) = .ok ⟨true,e.slots ((f.set! j .vacant).set! i (.object .done)),m⟩ := by
  have b : Buffer.Holds ((env .push x).slots f) i (room x.val).vec := .inl ((env .push x).held src)
  have w : liveAt ((env .push x).slots f) j = .ok (.word x.val.a) := (env .push x).live arg rfl
  dsimp only
  rw [Buffer.put b w (spare (x.ok.trans ok)),Env.put,Env.put,←pushed]; rfl

private theorem validIndex (x : Input s) : IR.Cmp.le.eval x.val.a x.val.vec.len.toUInt64 = s.at_ := by
  have h := cmp_le x.val.a.toNat_lt x.val.valid.length
  simpa [x.index] using h

private def reader [DecidableEq Instr] (p : Checked) (q : Operation) (s : Label) :
    Reader (env q (s := s)) p where
  worker := worker p q s
  primitive op f m := match op with
    | .len dst src =>
      if h : f.object? src = some .original then
        some ⟨true,f.set! dst (reg .len),m,fun x => by
          have a : Buffer.Holds ((env q x).slots f) src x.val.vec := .inl ((env q x).held h)
          dsimp only; rw [a.len_op,Env.put]; rfl⟩ else none
    | .put i j =>
      if h : q = .push ∧ s.ok ∧ f.object? i = some .grown ∧ f[j]? = some (reg .first) then
        some ⟨true,(f.set! j .vacant).set! i (.object .done),m,fun x => by
          obtain ⟨rfl,ok,src,arg⟩ := h; exact put x ok src arg⟩
      else none
    | _ => none
  compare f a b := match f,a,b with
    | .le,.ref .first,.ref .len => some ⟨s.at_,validIndex⟩
    | _,_,_ => none

private def cases_ [DecidableEq Instr] (p : Checked) (q : Operation) : Cases q.spec Label Mark State p where
  all := [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
  covers := by rintro ⟨_ | _,_ | _⟩ <;> decide
  classify := label
  world _ := env q
  pattern := pattern q
  meaning := meaning q
  reader := reader p q

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  Mutation.certify? (cases_ p q) proc q.arity

end Insert

end Vive.Core.Reference.Library.WordVector
