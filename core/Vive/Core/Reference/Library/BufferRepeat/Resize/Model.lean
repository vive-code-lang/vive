-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Fill
import Vive.Core.Reference.Library.Compaction.Truncate
import Vive.Core.Reference.Library.Collection.Capacity.Model
import Vive.Core.Reference.Library.Call

/-! Both policies copy the seed only after acquiring enough capacity.
    Truncation releases the suffix in order and retains the allocation. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Resize
open Machine
open Library.Compaction

abbrev Request := Fill.Request
variable {w : Bool}
def args (r : Request w) (cap : Nat) (xs : Array Value) := Fill.args cap xs r.stop r.value
def input (r : Request w) := args r r.cap r.live
def added (r : Request w) := r.stop.toNat - r.live.size
def extended (r : Request w) := r.live ++ (List.replicate (added r) r.value).toArray
def capacity (exactGrowth : Bool) (r : Request w) :=
  if r.stop.toNat ≤ r.cap then r.cap else Collection.Capacity.expand false exactGrowth r.cap r.stop.toNat
def ticket (e : Bool) (r : Request w) := Reference.request r.policy r.mem (capacity e r - r.cap)

def grow (e : Bool) (r : Request w) : Adapter.Call :=
  let offer := ticket e r
  let cap := if offer.1 then capacity e r else r.cap
  let xs := if offer.1 then extended r else r.live
  ⟨input r,r.mem,r.policy,if offer.1 then added r else 0,offer.1,args r cap xs,offer.2⟩

def resize (e : Bool) (r : Request w) : Adapter.Call :=
  if r.stop.toNat < r.live.size then
    let rest := r.live.toList.drop r.stop.toNat
    ⟨input r,r.mem,r.policy,rest.length,true,args r r.cap (Truncate.kept r.live r.stop),Truncate.discard r.mem rest⟩
  else grow e r

theorem bounds (e : Bool) (r : Request w) :
    r.cap ≤ capacity e r ∧ r.stop.toNat ≤ capacity e r ∧ capacity e r < 2^64 := by
  have := r.fit
  have := r.stop.toNat_lt
  simp only [capacity,Collection.Capacity.expand,Bool.false_eq_true,↓reduceIte,Collection.Capacity.growth,
    Collection.Capacity.top]
  repeat' split
  all_goals omega

end Vive.Core.Reference.Library.BufferRepeat.Resize
