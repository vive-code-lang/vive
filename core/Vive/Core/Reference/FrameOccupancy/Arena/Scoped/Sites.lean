-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Primitive
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Partition
import Vive.Core.Reference.FrameOccupancy.Arena.Execution

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Interleaving Machine
open FrameOccupancy.Composition (Matches Inputs)

variable {c : Arena.Certificate src p entry} {i : Nat} {inputs : Slots} {root : CheckedProc}

def Registered (c : Arena.Certificate src p entry) (q : CheckedProc) :=
  Hosted.Registered p c.names q ∧ q.decl.nativeLeaf.isNone

theorem registered (law : Certificate c) (h : Active c policy q args a supply) : Registered c a.frame.proc := by
  obtain ⟨_,saved,_⟩ := h.past
  exact ⟨Hosted.stays law.control h.start.proc saved,by simpa using Hosted.plain h.start.body saved⟩

theorem Certificate.locals (law : Certificate c) (here : Registered c q) : Linear.Local p.records q.decl :=
  let ⟨_,_,accepted⟩ := law.body q here.1 here.2
  accepted.1

theorem Certificate.entered (law : Certificate c) (typed : Inputs p.records c.root.decl args) :
    count c.root.decl (entrySlots c.root args) = count c.root.decl args := by
  have free := (law.locals ⟨⟨_,c.included,c.resolved⟩,c.local_⟩).entry typed
  apply unchanged
  intro i member
  by_cases formal : i < args.size
  · simp only [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left formal]
  rw [free i member (by rw [←typed.arity]; omega),CallInventory.value_eq_join,getElem?_neg args i formal]
  rfl

theorem Certificate.route (law : Certificate c) (here : Registered c q)
    (site : q.code[i]? = some (.step (.call name ts xs ws) y z)) (found : p.findProc? name = some child) :
    Route q.decl child.decl xs ws := by
  obtain ⟨_,_,accepted⟩ := law.body q here.1 here.2
  obtain ⟨inside,ins⟩ := Array.getElem?_eq_some_iff.mp site
  have proof := (accepted.2 ⟨_,inside⟩).1
  simpa only [Fin.getElem_fin,ins,connected,found,Option.any_some,decide_eq_true_eq] using proof

theorem Certificate.safe (law : Certificate c) (h : Active c policy q inputs a supply)
    (site : a.frame.proc.code[a.frame.pc]? = some ins) :
    ∃ args row, Matches p.records args row a.frame.slots ∧ Scoped.safe p a.frame.proc a.frame.pc row ins := by
  obtain ⟨registered_,plain⟩ := registered law h
  obtain ⟨_,flow,ok⟩ := law.body _ registered_ plain
  obtain ⟨args,⟨rows,info,point⟩,_⟩ := h.now
  cases Except.ok.inj (flow.symm.trans info.flow)
  obtain ⟨bound,found⟩ := Array.getElem?_eq_some_iff.mp site
  have known := (ok.2 ⟨_,bound⟩).2 (point.matched.realizes.size_eq.trans point.width)
  exact ⟨_,_,point.matched,by simpa [found] using known⟩

theorem Certificate.operation (law : Certificate c) (here : Active c policy q inputs a supply)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) :
    ∃ args row, Matches p.records args row a.frame.slots ∧ SafeOp p a.frame.proc.decl row op := by
  obtain ⟨args,row,seen,rule⟩ := law.safe here site
  exact ⟨_,_,seen,of_decide_eq_true (Bool.and_eq_true_iff.mp rule).1⟩

theorem Certificate.fork (law : Certificate c) (here : Active c policy q inputs a supply)
    (site : Parallel.site a.frame.proc a.frame.pc = .ok gate)
    (lf : findProc p gate.left.name = .ok l) (rf : findProc p gate.right.name = .ok r) :
    Route a.frame.proc.decl l.decl gate.left.slots [] ∧ Route a.frame.proc.decl r.decl gate.right.slots [] ∧
    ∃ args row, Matches p.records args row a.frame.slots ∧
      Captures a.frame.proc.decl row gate.left.slots ∧ Captures a.frame.proc.decl row gate.right.slots := by
  obtain ⟨_,launch,⟨_,callL⟩,⟨_,callR,_⟩⟩ := ParallelReturn.site_calls _ _ _ site
  obtain ⟨_,_,seen,rule⟩ := law.safe here launch
  have arms := (Bool.and_eq_true_iff.mp rule).2
  exact ⟨law.route (registered law here) callL (Hosted.found lf),
    law.route (registered law here) callR (Hosted.found rf),_,_,seen,by simpa [forked,site] using arms⟩

end Vive.Core.Reference.Ownership.Arena.Scoped
