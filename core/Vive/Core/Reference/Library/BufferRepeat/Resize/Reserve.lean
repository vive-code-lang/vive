-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Resize.Model
import Vive.Core.Reference.Library.Collection.Capacity.Laws
import Vive.Core.Reference.Library.Collection.Delegate

/-! The ordinary resize request passes an additional count to the
    vector reserve worker. Its ticket and capacity match the model. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Resize
open Machine
open Library.Compaction

open Collection
abbrev Reserve := Collection.Capacity.spec .vector (.reserve false)
def ask (r : Request w) : Collection.Capacity.Request .vector where
  source := ⟨r.cap,r.live⟩
  valid := ⟨r.valid,by change r.cap≤2^64-1; have := r.fit; omega⟩
  n := (added r).toUInt64
  policy := r.policy
  mem := r.mem

def provider? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Reserve p q) :=
  Delegate.lift (c:=Collection.Capacity.resize .vector (.reserve false)) Reserve Collection.Capacity.Request.input
    (Collection.Capacity.exact .vector (.reserve false) (by intro _; simp)) p q

theorem needed (r : Request w) : (ask r).n.toNat=added r := by
  have := r.stop.toNat_lt
  have fit : added r < 2^64 := by unfold added; omega
  exact UInt64.toNat_ofNat_of_lt' fit

theorem difference (r : Request w) (big : r.live.size ≤ r.stop.toNat) :
    (added r).toUInt64 = r.stop - r.live.size.toUInt64 := by
  simpa only [added,UInt64.ofNat_toNat] using UInt64.ofNat_sub big

theorem amount (r : Request w) (big : r.live.size ≤ r.stop.toNat) :
    Collection.Capacity.next (ask r) (.reserve false) = capacity false r := by
  have need : r.live.size + (ask r).n.toNat = r.stop.toNat := by rw [needed,added]; omega
  change (if r.live.size+(ask r).n.toNat ≤ r.cap then r.cap else
      Collection.Capacity.expand false false r.cap (r.live.size+(ask r).n.toNat)) = _
  rw [need]
  rfl

theorem allotted (r : Request w) (big : r.live.size ≤ r.stop.toNat) :
    Collection.Capacity.result (ask r) (.reserve false) =
      let (ok,m) := ticket false r
      ⟨ok,if ok then capacity false r else r.cap,m⟩ := by
  obtain ⟨kept,_,fit⟩ := bounds false r
  have hi : capacity false r ≤ Collection.Capacity.Style.vector.limit := by
    change _ ≤ 2^64-1
    omega
  rw [Collection.Capacity.result,amount r big,if_pos hi,Collection.Capacity.acquire]
  have charge : Collection.Capacity.charge (ask r) (capacity false r)=capacity false r-r.cap := by
    change (if capacity false r < r.cap then capacity false r else capacity false r-r.cap) = _
    exact if_neg (Nat.not_lt_of_ge kept)
  have save : Collection.Capacity.released (ask r) (capacity false r)=0 := by
    change (if capacity false r < r.cap then r.cap else 0) = _
    exact if_neg (Nat.not_lt_of_ge kept)
  rw [charge,save,show Reference.request (ask r).policy (ask r).mem (capacity false r - r.cap)=ticket false r from rfl]
  change (if (ticket false r).fst then _ else _) = _
  generalize h : ticket false r = offer
  obtain ⟨_ | _,m⟩ := offer <;> rfl

def reserveArgs (r : Request w) (cap : Nat) := #[some (.buffer cap r.live),word (added r).toUInt64]

theorem reserved (c : Adapter.Implementation Reserve p q) (r : Request w)
    (big : r.live.size ≤ r.stop.toNat) (award : ticket false r=(ok,m)) :
    Returns p r.policy c.cost.fixed (frame q (reserveArgs r r.cap)) r.mem ok
      (reserveArgs r (if ok then capacity false r else r.cap)) m := by
  have result := c.executes (ask r)
  simp only [Reserve,Collection.Capacity.spec,allotted r big,award,Collection.Capacity.Request.call,
    Adapter.Cost.bound,Nat.mul_zero,Nat.add_zero,Adapter.Call.runs] at result
  exact result

end Vive.Core.Reference.Library.BufferRepeat.Resize
