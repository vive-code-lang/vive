-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Call

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

abbrev Target (p : Checked) := Worker p (fun _ => Unit)

def target (p : Checked) (q : CheckedProc) (pc : Nat) : Option (Target p) :=
  Worker.find? p q pc fun _ => some ()

abbrev Post := Bool → Slots → Memory → Prop

def Produces (p : Checked) (policy : RunPolicy) (frame : Machine.Frame) (m : Memory) (P : Post) :=
  ∃ fuel ok fields after, Returns p policy fuel frame m ok fields after ∧ P ok fields after

theorem Produces.weaken (h : Produces p pol f m P) (next : ∀ b xs t, P b xs t → Q b xs t) :
    Produces p pol f m Q := by
  obtain ⟨n,b,xs,t,run_,done⟩ := h
  exact ⟨n,b,xs,t,run_,next b xs t done⟩

def Post.exact (ok : Bool) (fields : Slots) (m : Memory) : Post := fun success values after =>
  success = ok ∧ values = fields ∧ after = m

theorem Produces.returns (run_ : Produces p pol f m (Post.exact ok fields after)) :
    ∃ fuel, Returns p pol fuel f m ok fields after := by
  obtain ⟨n,_,_,_,ran,rfl,rfl,rfl⟩ := run_
  exact ⟨n,ran⟩

variable {p : Checked} {pol : RunPolicy} {m : Memory}

/-- Any completed run, regardless of fuel, observes the proved outcome. -/
theorem Produces.observed (h : Produces p pol f m P)
    (actual : Machine.exec p pol fuel f [] m = .ok (stop,t)) :
    ∃ ok out slots, stop = .returned ok slots ∧ Prefix out slots ∧ P ok out t := by
  obtain ⟨n,ok,out,last,⟨slots,run_,pref⟩,post⟩ := h
  have eq := (Library.more actual (Nat.le_max_left fuel n)).symm.trans (Library.more run_ (Nat.le_max_right fuel n))
  obtain ⟨res,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
  exact ⟨ok,out,slots,res,pref,post⟩

end ViveProofs.Libraries.IndexedSort
