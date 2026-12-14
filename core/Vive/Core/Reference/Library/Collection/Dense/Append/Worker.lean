-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Transfer
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

namespace Vive.Core.Reference.Library.Collection.Dense.Append
open Adapter Preflight Transfer
variable [DecidableEq Instr]

def tagged (f : Edit.Format) := f.returned (flow:=.status) ∘ spec
private def plan (r : Request) : Plan := ⟨r.src,r.dst,r.resized,0,r.policy,r.mem,r.allocation.mem⟩
private def label (r : Request) := Label.mk (position 0 r.src.len) r.allocation.ok
private def values (r : Sample label b) := plan r.val
private def ask (target : Role) := #[obj target,reg .len]

private def allocate (d : Implementation reserve p q) :
    Summary (Transfer.world (values (b:=b))) p (entry (Transfer.world values) q (ask .dst)) 0 :=
  ⟨b.ok,ask .ready,1,⟨d.cost.fixed,0⟩,false,fun x => by
    have ok : x.val.allocation.ok = b.ok := congrArg Label.ok x.property
    rw [←ok]
    have run := d.executes x.val.reserve
    change Returns _ _ (d.cost.bound 0) _ _ _ _ _ at run
    simp only [Cost.bound,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at run ⊢
    exact run,by intro z;contradiction⟩

private def pattern (b : Label) : Pattern Mark (Payload Mark Role) :=
  let owners := #[obj .dst,obj .src]
  if b.order = .eq then ⟨owners,true,owners,0⟩
  else ⟨owners,b.ok,if b.ok then #[obj .joined,obj .head] else #[obj .ready,obj .src],1⟩

def paths (p : Checked) : Cases spec Label Mark (Payload Mark Role) p where
  all := all
  covers := covers
  classify := label
  world _ := Transfer.world values
  pattern := pattern
  meaning b x := by
    rcases x with ⟨r,rfl⟩
    change (pattern (label r)).eval (plan r).env = spec r
    by_cases zero : position 0 r.src.len = .eq
    · have empty : r.src.len = 0 := (same.mp zero).symm
      simp only [pattern,label,zero,↓reduceIte,spec,Request.result,if_pos empty]
      rfl
    · have ne : r.src.len ≠ 0 := fun eq => zero (same.mpr eq.symm)
      simp only [pattern,label,zero,↓reduceIte,spec,Request.result,if_neg ne]
      by_cases h : r.allocation.ok
      · simp only [h,↓reduceIte]
        rfl
      · have no := Bool.eq_false_iff.mpr h
        simp only [no,Bool.false_eq_true,↓reduceIte]
        change (⟨_,_,_,_,false,fields r.resized r.src,_⟩ : Call) = _
        rw [refused r no]; rfl
  reader b := Transfer.reader values
    {primitive := structured? (fun x => (values x).values)
     worker := fun q f m => do
      if h : f=ask .dst ∧ m=0 then
        let d ← reserve? p q
        return h.1 ▸ h.2 ▸ allocate d
      none}
    (.lit 0) b (fun _ => rfl) (fun x => x.val.source) (fun x => congrArg Label.order x.property)
    (by
      intro h x
      exact ⟨Nat.zero_le _,space x.val ((congrArg Label.ok x.property).trans h)⟩)

def read? (p : Checked) (q : CheckedProc) := (paths p).certify? q
def tagged? (f : Edit.Format) (p : Checked) (q : CheckedProc) :=
  f.read? (flow:=.status) (paths p) (fun _ _ => ⟨_,rfl⟩) q

end Vive.Core.Reference.Library.Collection.Dense.Append
