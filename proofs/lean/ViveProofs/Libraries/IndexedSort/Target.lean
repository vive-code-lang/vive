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

end ViveProofs.Libraries.IndexedSort
