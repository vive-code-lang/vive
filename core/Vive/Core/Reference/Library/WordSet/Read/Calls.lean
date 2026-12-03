-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Read.Slots

/-! Lookup workers accept a reference to a resident word or a
    scalar. They compute the same bucket and return a reference
    carrying the sought word on the hit edge. -/
namespace Vive.Core.Reference.Library.WordSet.Read

open Adapter
def opts (b : Bool) (s : Slot) := if b then s else .vacant
def search (ref : Bool) (p i : Slot) :=
  #[val ref (.atom .old),val ref (.atom .dir),reg .mask,key ref,reg .hash,p,i]
def loans (p i item : Slot) := (search true p i).push item
def findIn := loans .vacant .vacant .vacant
def findOut (b : Bool) := loans (reg .ptr) (opts b (reg .idx)) (opts b (key true))
def hashIn (r : Bool) := #[key r,lit 0]
def hashOut (r : Bool) := #[key r,reg .hash]

private def hashCall (c : Hash.Certificate v p q) (b) : Summary (world b) p (entry (world b) q (hashIn v)) 0 :=
  ⟨true,hashOut v,0,⟨c.cost.fixed,0⟩,false,fun x => by
    let a : Hash.Input := ⟨x.val.key,x.val.mem,x.val.policy⟩
    have h := c.executes a
    have e : Cost.bound ⟨c.cost.fixed,0⟩ (world b x).units = c.cost.bound 0 := by simp [Cost.bound]
    dsimp only; rw [e]
    cases v <;> exact h,by intro n; contradiction⟩
private theorem render (x : Input b) : (Find.spec x.val).out=(world b x).slots (findOut b) := by
  change Find.args x.val (word (predWord x.val)) (Find.argIndex x.val.index) (Find.loan x.val x.val.index)=_
  cases b
  · rw [absent x]; rfl
  · have equal := x.val.matched (found_ x)
    rw [found_ x]
    change Find.args x.val _ _ (some (.reference (.word (x.val.t.get (idx x.val)))))=_
    rw [equal]; rfl
private def findCall (c : Find.Worker p q) (b) : Summary (world b) p (entry (world b) q findIn) 0 :=
  ⟨b,findOut b,0,c.cost,false,fun x => by
    have h := c.executes x.val
    have ok : (Find.spec x.val).ok=b := x.val.present.trans x.property
    unfold Call.runs at h
    rw [render,ok] at h
    exact h,by intro n; contradiction⟩

def worker (p : Checked) (b : Bool) : Summarize (world b) p := fun q f m => do
  if h : f=findIn ∧ m=0 then
    let c ← Find.raw? p q
    return h.1 ▸ h.2 ▸ findCall c b
  for ref in [true,false] do
    if h : f=hashIn ref ∧ m=0 then
      let c ← Hash.raw? ref p q
      return h.1 ▸ h.2 ▸ hashCall c b
  none

def rawPattern (b : Bool) : Pattern Mark Part :=
  ⟨search false .vacant .vacant,b,search false (reg .ptr) (opts b (reg .idx)),0⟩
theorem rawMeaning (b) (x : Input b) : (rawPattern b).eval (world b x) = rawSpec x.val := by
  have ok : x.val.has=b := x.property
  unfold rawSpec; rw [ok]
  cases b
  · rw [absent x]; rfl
  · rw [found_ x]; rfl

end Vive.Core.Reference.Library.WordSet.Read
