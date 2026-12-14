-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Slots
import Vive.Core.Reference.Library.WordSet.Rehash.Reader
import Vive.Core.Reference.Library.WordSet.Growth.Reader

/-! Connect the four selected workers used by reservation
    and insertion. The search returns its terminal predecessor
    for reuse in the old directory; rehash supplies a new one. -/
namespace Vive.Core.Reference.Library.WordSet.Write

open Adapter
private def pair (n : Slot) := #[reg .key,n]
private def hashCall (c : Hash.Certificate false p q) (k : Path true) :
    Summary (env k) p (entry (env k) q (pair (lit 0))) 0 :=
  ⟨true,pair (reg .hash),0,⟨c.cost.fixed,0⟩,false,fun x => by
    have h := c.executes ⟨x.val.key,x.val.mem,x.val.policy⟩
    have eq : Cost.bound ⟨c.cost.fixed,0⟩ (env k x).units=c.cost.bound 0 := by simp [Cost.bound]
    dsimp only; rw [eq]; exact h,by intro no; contradiction⟩
private def keyRef : Slot := .object (.ref (.word (.ref .key)))
private def findFrame (p i r : Slot) :=
  #[.object (.ref (.atom (.row false))),.object (.ref (.atom (.dir false))),
    reg (.mask false),keyRef,reg .hash,p,i,r]
private def findIn := findFrame .vacant .vacant .vacant
private def findOut (k : Path true) :=
  findFrame (reg .pred) (if k.dup then reg .found else .vacant) (if k.dup then keyRef else .vacant)
private theorem find (k : Path true) (x : Group k) : (Find.spec x.val).out=(env k x).slots (findOut k) := by
  let y : Read.Input k.dup := ⟨x.val,contains (follows x)⟩
  change (Find.spec y.val).out=_
  rw [Read.render y]
  unfold Read.findOut Read.opts findOut
  split <;> rfl
private def search (c : Find.Worker p q) (k : Path true) : Summary (env k) p (entry (env k) q findIn) 0 :=
  ⟨k.dup,findOut k,0,c.cost,false,fun x => by
    have h := (c.executes x.val).extend (c.cost.mono x.val.word_bound)
    have e : (Find.spec x.val).ok=k.dup := x.val.present.trans (contains (follows x))
    unfold Call.runs at h;rw [e,find] at h;exact h,by intro no;contradiction⟩
private def lookup (p : Checked) (k : Path true) : Summarize (env k) p := fun q f m => do
  if h : f=findIn ∧ m=0 then
    let c ← Find.raw? p q
    return h.1 ▸ h.2 ▸ search c k
  if h : f=pair (lit 0) ∧ m=0 then
    let c ← Hash.raw? false p q
    return h.1 ▸ h.2 ▸ hashCall c k
  none

private def sizeFrame (b : Bool) (n : Slot) := #[n,if b then lit 2 else reg .need]
private def growSpec (b : Bool) := if b then Growth.stepSpec true else Growth.spec
private def grow? (b : Bool) (p : Checked) (q : CheckedProc) : Option (Implementation (growSpec b) p q) :=
  match b with | true => Growth.Step.raw? true p q | false => Growth.raw? p q
private def planCall (c : Implementation (growSpec b) p q) (k : Path b) (yes : k.ready) :
    Summary (env k) p (entry (env k) q (sizeFrame b (reg .cap))) 0 :=
  ⟨k.issued,sizeFrame b (reg .width),0,⟨c.cost.fixed,0⟩,false,fun x => by
    have h := c.executes (start x.val)
    have ok : (growSpec b (start x.val)).ok=k.issued := by
      have answer := selected (follows x) yes
      cases b <;> exact answer
    unfold Call.runs at h; rw [ok] at h
    have eq : Cost.bound ⟨c.cost.fixed,0⟩ (env k x).units=c.cost.bound 0 := by simp [Cost.bound]
    dsimp only; rw [eq]; cases b <;> exact h,by intro no; contradiction⟩
private def move (s : Bool) := #[atom (.row s),atom (.dir s),reg (.mask s),reg (.top s),reg (.free s),reg .width]
private def moveCall (c : Rehash.Worker p q) (k : Path b) (yes : k.issued) :
    Summary (env k) p (entry (env k) q (move false)) 0 :=
  ⟨k.ok,move true,1,c.cost,false,fun x => by
    have h := c.executes (job b x.val)
    have ok : (Rehash.spec (job b x.val)).ok=k.ok := answer (follows x) yes
    have units : (Rehash.spec (job b x.val)).units = (env k x).units := Rehash.word_work _
    unfold Call.runs at h; rw [ok,units] at h; exact h,by intro no; contradiction⟩
private def trySize (p : Checked) (k : Path b) : Summarize (env k) p := fun q f m => do
  if h : f=sizeFrame b (reg .cap) ∧ m=0 ∧ k.ready then
    let c ← grow? b p q
    return h.1 ▸ h.2.1 ▸ planCall c k h.2.2
  if h : f=move false ∧ m=0 ∧ k.issued then
    let c ← Rehash.raw? p q
    return h.1 ▸ h.2.1 ▸ moveCall c k h.2.2
  none
def worker (p : Checked) : (b : Bool) → (k : Path b) → Summarize (env k) p
  | true,k => fun q f m => lookup p k q f m <|> trySize p k q f m
  | false,k => trySize p k

end Vive.Core.Reference.Library.WordSet.Write
