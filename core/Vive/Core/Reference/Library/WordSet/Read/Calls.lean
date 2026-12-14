-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Read.Slots

/-! Readers and writers follow the same borrowed chain lookup.
    A hit lends the resident key at the returned index. -/
namespace Vive.Core.Reference.Library.WordSet.Read

open Adapter
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]
private def loans (p i item : Slot) :=
  #[val true (.atom .old),val true (.atom .dir),reg .mask,key true,reg .hash,p,i,item]
def findIn := loans .vacant .vacant .vacant
def findOut (b : Bool) := loans (reg .ptr) (opts b (reg .idx)) (opts b (held true))
def hashIn (r : Bool) := #[key r,lit 0]
def hashOut (r : Bool) := #[key r,reg .hash]

private def hashCall (c : Hash.Certificate v p q K) (b) : Summary (world K b) p (entry (world K b) q (hashIn v)) 0 :=
  ⟨true,hashOut v,0,c.cost,false,fun x => by
    let a : Hash.Input K := ⟨x.val.query,x.val.mem,x.val.policy⟩
    have enough : Key.work x.val.query ≤ x.val.work := Nat.le_add_right ..
    have h := (c.executes a).extend (c.cost.mono enough)
    cases v <;> exact h,by intro n; contradiction⟩
theorem render (x : Input b K) : (Find.spec x.val).out=(world K b x).slots (findOut b) := by
  change Find.args x.val (word (predWord x.val)) (Find.argIndex x.val.index) (Find.loan x.val x.val.index)=_
  cases b
  · rw [absent x]; rfl
  · have equal := x.val.matched (found_ x)
    rw [found_ x]
    change Find.args x.val _ _ (some (.reference (WordDeque.Resident.value (x.val.t.get (idx x.val)))))=_
    rw [equal]; rfl
private def findCall (c : Find.Worker p q K) (b) : Summary (world K b) p (entry (world K b) q findIn) 0 :=
  ⟨b,findOut b,0,c.cost,false,fun x => by
    have h := c.executes x.val
    have ok : (Find.spec x.val).ok=b := x.val.present.trans x.property
    unfold Call.runs at h
    rw [render,ok] at h
    exact h,by intro n; contradiction⟩

def worker [Hash.Select K] [Find.Compare K] (p : Checked) (b : Bool) : Summarize (world K b) p := fun q f m => do
  if h : f=findIn ∧ m=0 then
    let c ← Find.raw? (K:=K) p q
    return h.1 ▸ h.2 ▸ findCall c b
  for ref in [true,false] do
    if h : f=hashIn ref ∧ m=0 then
      let c ← Hash.Select.read? (K:=K) ref p q
      return h.1 ▸ h.2 ▸ hashCall c b
  none

end Vive.Core.Reference.Library.WordSet.Read
