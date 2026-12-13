-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Model
import Vive.Core.Reference.DequeRead
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Body

/-! The existing checked wrap worker implements a single subtraction.
    A deque index is at most one turn from the head and the sum of
    the two indices fits in a word. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

open Adapter
theorem wrapped (bound : a+d < 2^64) (cap : n < 2^64) :
    DequeRead.wrapped (a+d).toUInt64 n.toUInt64 = (Cycle.after n a d).toUInt64 := by
  unfold DequeRead.wrapped Cycle.after
  simp only [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' bound,UInt64.toNat_ofNat_of_lt' cap]
  split
  · rfl
  · exact word_sub (by omega)

theorem Ring.Valid.wrap {v : Ring α} (valid : v.Valid) (i : Nat) (bound : i ≤ v.cap) :
    DequeRead.wrapped (v.head+i).toUInt64 v.cap.toUInt64 = (v.pos i).toUInt64 :=
  wrapped (valid.add bound) valid.word

namespace Wrap
variable {W V I : Type} {env : World I W V}
abbrev Certificate (q : CheckedProc) := Body q DequeRead.wrapCode 0
def certify? [DecidableEq Instr] (q : CheckedProc) := body? q DequeRead.wrapCode 0

def args (n cap : Number W) : Template W V := #[.word n,.word cap]

def summary (c : Certificate q) (n cap out : Number W)
    (eq : ∀ x, DequeRead.wrapped ((env x).number n) ((env x).number cap) = (env x).number out) :
    Summary env p (entry env q (args n cap)) m :=
  ⟨true,args out cap,m,⟨3,0⟩,false,fun x => by
    have run := DequeRead.wrap_exec (p := p) (policy := (env x).policy) (m := (env x).memory m)
      c.same c.vacant ((env x).number n) ((env x).number cap)
    rw [eq] at run
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]
    exact ⟨_,run,rfl⟩,by intro h; contradiction⟩

def worker [DecidableEq W] [DecidableEq V] [DecidableEq Instr] (n cap out : Number W)
    (eq : ∀ x, DequeRead.wrapped ((env x).number n) ((env x).number cap) = (env x).number out) :
    Summarize env p := fun q f _ => do
  if h : f = args n cap then
    let c ← certify? q
    return h ▸ summary c.down n cap out eq
  none
end Wrap

end Vive.Core.Reference.Library.WordDeque
