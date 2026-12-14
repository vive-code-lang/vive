-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Primitive
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Partition
import Vive.Core.Reference.FrameOccupancy.Arena.Execution

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Interleaving Machine
open FrameOccupancy.Composition (Matches Inputs)

variable {c : Arena.Certificate src p entry} {i : Nat} {inputs : Slots} {root : CheckedProc}

theorem Certificate.entered (law : Certificate c) (typed : Inputs p.records c.root.decl args) :
    count c.root.decl (entrySlots c.root args) = count c.root.decl args := by
  have free := (law.valid.locals c.registered).entry typed
  apply unchanged
  intro i member
  by_cases formal : i < args.size
  · simp only [entrySlots_value formal]
  rw [free i member (by rw [←typed.arity]; omega),CallInventory.value_eq_join,getElem?_neg args i formal]
  rfl

theorem Certificate.route (law : Certificate c) (here : Registered c q)
    (site : q.code[i]? = some (.step (.call name ts xs ws) y z)) (found : p.findProc? name = some child) :
    Route q.decl child.decl xs ws := by
  have proof : connected p q _ := law.valid.site here site
  simpa only [connected,found,Option.any_some,decide_eq_true_eq] using proof

theorem Certificate.operation (law : Certificate c) (here : Active c policy q inputs a supply)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) :
    ∃ args row, Matches p.records args row a.frame.slots ∧ SafeOp p a.frame.proc.decl row op := by
  obtain ⟨args,row,seen,rule⟩ := law.valid.safe law.control here site
  exact ⟨_,_,seen,of_decide_eq_true (Bool.and_eq_true_iff.mp rule).1⟩

theorem Certificate.fork (law : Certificate c) (here : Active c policy q inputs a supply)
    (site : Parallel.site a.frame.proc a.frame.pc = .ok gate)
    (lf : findProc p gate.left.name = .ok l) (rf : findProc p gate.right.name = .ok r) :
    Route a.frame.proc.decl l.decl gate.left.slots [] ∧ Route a.frame.proc.decl r.decl gate.right.slots [] ∧
    ∃ args row, Matches p.records args row a.frame.slots ∧
      Captures a.frame.proc.decl row gate.left.slots ∧ Captures a.frame.proc.decl row gate.right.slots := by
  obtain ⟨_,launch,⟨_,callL⟩,⟨_,callR,_⟩⟩ := ParallelReturn.site_calls _ _ _ site
  obtain ⟨_,_,seen,rule⟩ := law.valid.safe law.control here launch
  have arms := (Bool.and_eq_true_iff.mp rule).2
  exact ⟨law.route (here.registered law.control) callL (Hosted.found lf),
    law.route (here.registered law.control) callR (Hosted.found rf),_,_,seen,by simpa [forked,site] using arms⟩

end Vive.Core.Reference.Ownership.Arena.Scoped
