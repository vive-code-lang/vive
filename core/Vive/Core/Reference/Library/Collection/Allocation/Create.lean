-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Allocation.Issue

/-! Recognize a new dense buffer, sparse allocation or zeroed
    owner and its exact sequence of allocation attempts. -/
namespace Vive.Core.Reference.Library.Collection

namespace Issue
variable {c : Contract} {b : Branch c}

def op (dst : Nat) (a : Arg) : Kind → Op
  | .owner => .alloc dst a | .buffer => .init dst a | .sparse => .sinit dst a
private theorem fresh (k : Kind) (r : Input) (s : Slots) (h : readArg s a=.ok (evaluate r n)) :
    runOp r.policy s m (op dst a k)=.ok (perform (.fresh k n) r m s dst) := by
  let amount := (evaluate r n).toNat
  have serial := requested r.policy m amount
  unfold amount at serial
  cases k <;>
    simp only [runOp,op,perform,Demand.ask,Demand.alloc,Demand.build,Kind.fresh,Demand.paid,Demand.relinquish,
      Demand.creates,Reference.newOwner,h,index,bind,Except.bind,pure,Except.pure,Nat.add_zero,Nat.sub_zero] <;>
    cases (Reference.request r.policy m (evaluate r n).toNat).fst <;> first | rfl | simp [serial]

def create? (b : Branch c) (k : Kind) (dst : Nat) (a : Arg) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (world b) (op dst a k) f m) := do
  let ⟨i,h⟩ ← Adapter.Reader.number f a
  inspect? b (.fresh k (Adapter.Formula.get i)) _ dst f m (fun x _ => fresh k x.val _ (wordValue x h))
end Issue

end Vive.Core.Reference.Library.Collection
