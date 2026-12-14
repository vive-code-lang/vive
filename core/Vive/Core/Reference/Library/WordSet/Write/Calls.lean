-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Slots
import Vive.Core.Reference.Library.WordSet.Rehash.Reader
import Vive.Core.Reference.Library.WordSet.Growth.Reader

/-! Connect the four selected workers used by reservation
    and insertion. The search returns its terminal predecessor
    for reuse in the old directory; rehash supplies a new one. -/
namespace Vive.Core.Reference.Library.WordSet.Write
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]

open Adapter
private def pair (n : Slot) := #[atom .offer,n]
private def hashCall (c : Hash.Certificate false p q K) (k : Path true) :
    Summary (env K k) p (entry (env K k) q (pair (lit 0))) 0 :=
  ⟨true,pair (reg .hash),0,c.cost,false,fun x =>
    (c.executes ⟨x.val.query,x.val.mem,x.val.policy⟩).extend
      (c.cost.mono (Nat.le_trans (Nat.le_add_right ..) (Nat.le_max_left ..))),by intro no;contradiction⟩
private def keyRef : Slot := .object (.ref (.atom .offer))
private def findFrame (p i r : Slot) :=
  #[.object (.ref (.atom (.row false))),.object (.ref (.atom (.dir false))),
    reg (.mask false),keyRef,reg .hash,p,i,r]
private def findIn := findFrame .vacant .vacant .vacant
private def findOut (k : Path true) :=
  findFrame (reg .pred) (if k.dup then reg .found else .vacant) (if k.dup then .object (.ref (.atom .stored)) else .vacant)
private theorem find (k : Path true) (x : Group K k) : (Find.spec x.val.toRequest).out=(env K k x).slots (findOut k) := by
  let y : Read.Input k.dup K := ⟨x.val.toRequest,contains (follows x)⟩
  change (Find.spec y.val).out=_
  rw [Read.render y]
  unfold Read.findOut Read.opts findOut
  split <;> rfl
private def search (c : Find.Worker p q K) (k : Path true) : Summary (env K k) p (entry (env K k) q findIn) 0 :=
  ⟨k.dup,findOut k,0,c.cost,false,fun x => by
    have bound : x.val.work ≤ units true x.val := Nat.le_max_left ..
    have h := (c.executes x.val.toRequest).extend (c.cost.mono bound)
    have e : (Find.spec x.val.toRequest).ok=k.dup := x.val.present.trans (contains (follows x))
    unfold Call.runs at h;rw [e,find] at h;exact h,by intro no;contradiction⟩
private def lookup [Hash.Select K] [Find.Compare K] (p : Checked) (k : Path true) : Summarize (env K k) p := fun q f m => do
  if h : f=findIn ∧ m=0 then
    let c ← Find.raw? (K:=K) p q
    return h.1 ▸ h.2 ▸ search c k
  if h : f=pair (lit 0) ∧ m=0 then
    let c ← Hash.Select.read? (K:=K) false p q
    return h.1 ▸ h.2 ▸ hashCall c k
  none

private def sizeFrame (b : Bool) (n : Slot) := #[n,if b then lit 2 else reg .need]
private def growSpec (b : Bool) := if b then Growth.stepSpec true else Growth.spec
private def grow? (b : Bool) (p : Checked) (q : CheckedProc) : Option (Implementation (growSpec b) p q) :=
  match b with | true => Growth.Step.raw? true p q | false => Growth.raw? p q
private def planCall (c : Implementation (growSpec b) p q) (k : Path b) (yes : k.ready) :
    Summary (env K k) p (entry (env K k) q (sizeFrame b (reg .cap))) 0 :=
  ⟨k.issued,sizeFrame b (reg .width),0,⟨c.cost.fixed,0⟩,false,fun x => by
    have h := c.executes (start x.val)
    have ok : (growSpec b (start x.val)).ok=k.issued := by
      have answer := selected (follows x) yes
      cases b <;> exact answer
    unfold Call.runs at h; rw [ok] at h
    have eq : Cost.bound ⟨c.cost.fixed,0⟩ (env K k x).units=c.cost.bound 0 := by simp [Cost.bound]
    dsimp only; rw [eq]; cases b <;> exact h,by intro no; contradiction⟩
private def move (s : Bool) := #[atom (.row s),atom (.dir s),reg (.mask s),reg (.top s),reg (.free s),reg .width]
private def moveCall (c : Rehash.Worker p q K) (k : Path b) (yes : k.issued) :
    Summary (env K k) p (entry (env K k) q (move false)) 0 :=
  ⟨k.ok,move true,1,c.cost,false,fun x => by
    have bound : Rehash.work x.val.t.slots ≤ units b x.val := by
      unfold units;split <;> first | exact Nat.le_max_right .. | exact Nat.le_refl _
    have h := (c.executes (job b x.val)).extend (c.cost.mono bound)
    have ok : (Rehash.spec (job b x.val)).ok=k.ok := answer (follows x) yes
    unfold Call.runs at h; rw [ok] at h;exact h,by intro no;contradiction⟩
private def trySize [Hash.Select K] (p : Checked) (k : Path b) : Summarize (env K k) p := fun q f m => do
  if h : f=sizeFrame b (reg .cap) ∧ m=0 ∧ k.ready then
    let c ← grow? b p q
    return h.1 ▸ h.2.1 ▸ planCall c k h.2.2
  if h : f=move false ∧ m=0 ∧ k.issued then
    let c ← Rehash.raw? p q
    return h.1 ▸ h.2.1 ▸ moveCall c k h.2.2
  none
def worker [Hash.Select K] [Find.Compare K] (p : Checked) : (b : Bool) → (k : Path b) → Summarize (env K k) p
  | true,k => fun q f m => lookup p k q f m <|> trySize p k q f m
  | false,k => trySize p k

end Vive.Core.Reference.Library.WordSet.Write
