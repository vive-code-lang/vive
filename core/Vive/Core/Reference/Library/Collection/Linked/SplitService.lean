-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.SplitState
import Vive.Core.Reference.Library.Collection.Linked.TransferLoop

/-! Project the allocation and transfer workers into the split
    wrapper. A denied allocation has the same vacant output
    as its own input, with the exact staged final memory. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Split
open Adapter
variable {k : Checks}
private def observed : Plan :=
  let v := Common.view .source
  ⟨#[v,.vacant],true,#[v,num .len],0⟩
private def length? (p : Checked) (k : Checks) : Summarize (world k) p :=
  Delegate.service (spec:=Common.size) 0 observed (fun x => x.val.src) (fun _ => Nat.zero_le _) (fun _ => rfl) (Common.size? p)
private def init (k : Checks) : Plan :=
  let n := num (qty k)
  ⟨#[.vacant,n],k.grant,#[if k.grant then obj .fresh else .vacant,n],1⟩
private theorem published (r : Request) :
    allocation r =
      ⟨#[none,Library.word (amount r).toUInt64],r.src.mem,r.src.policy,0,issued r,
        #[if issued r then some (fresh r).arena.pack else none,Library.word (amount r).toUInt64],(allocation r).final⟩ := by
  cases e : issued r
  · have denied := ((Creation.plan (create r)).refused e).1
    change (allocation r).out=#[none,Library.word (amount r).toUInt64] at denied
    have mem : (allocation r).initial=r.src.mem ∧ (allocation r).policy=r.src.policy ∧ (allocation r).units=0 ∧
        (allocation r).args=#[none,Library.word (amount r).toUInt64] := by
      unfold allocation Creation.spec Construction.Plan.spec; split <;> exact ⟨rfl,rfl,rfl,rfl⟩
    change Call.mk (allocation r).args (allocation r).initial (allocation r).policy (allocation r).units (issued r) (allocation r).out _=_
    rw [mem.1,mem.2.1,mem.2.2.1,mem.2.2.2,e,denied]; rfl
  · exact Creation.exact e
private theorem issued_ (x : Input k) : Creation.spec (create x.val)=Delegate.packet (world k x) 0 (init k) 0 := by
  change allocation x.val=_
  rw [published,grant x,←capacity x]
  cases k with | mk _ b _ => cases b <;> rfl
private theorem units (x : Input k) : (Creation.spec (create x.val)).units=0 := by change (allocation x.val).units=0; rw [published]
private def init? (p : Checked) (k : Checks) : Summarize (world k) p :=
  Delegate.service (spec:=Creation.spec) 0 (init k) (fun x => create x.val)
    (fun x => by rw [units]; exact Nat.zero_le _) (fun x => by rw [units]; exact issued_ x) (Common.init? p)

def transfer (k : Checks) : Plan :=
  let n := num (qty k)
  let rev := Common.bit k.back
  ⟨#[obj .source,obj .fresh,n,rev],true,#[obj .kept,obj .moved,n,rev],1⟩
def request (x : Input k) := Transfer.Request.mk (pair x.val) k.back (amount x.val) (ready _)
private theorem moves (x : Input k) :
    Transfer.spec (request x)=Delegate.packet (world k x) 1 (transfer k) (amount x.val) := by
  have n := capacity x
  change Call.mk #[_,_,Library.word (amount x.val).toUInt64,_] _ _ _ _ #[_,_,Library.word (amount x.val).toUInt64,_] _=_
  rw [←n]; rfl
private def transfer? [DecidableEq Instr] (p : Checked) (k : Checks) : Summarize (world k) p :=
  Delegate.service (spec:=Transfer.spec) 1 (transfer k) request (fun _ => Nat.le_refl _) moves (Transfer.certify? p)
def worker [DecidableEq Instr] (p : Checked) (k : Checks) : Summarize (world k) p :=
  fun q f m => length? p k q f m <|> init? p k q f m <|> transfer? p k q f m
end Split
end Linked

end Vive.Core.Reference.Library.Collection
