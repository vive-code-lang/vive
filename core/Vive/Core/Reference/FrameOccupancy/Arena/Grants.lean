-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Destination.Interleaving
import Vive.Core.Reference.FrameOccupancy.Arena.Frame

namespace Vive.Core.Reference.Ownership.Arena
open Destination

/-- A certified worker or ticket issuer can discharge the reservation
    premise from its actual instruction and the shared arena history. -/
theorem Access.worker {id : Nat} {f : Worker.Cursor}
    (history : Worker.Schedule id n workers actors fills cells) (atWorker : workers who = some f)
    (verified : f.profile.Accepts child gives)
    (site : f.frame.proc.code[f.frame.pc]? = some (.step (.destination op) y z))
    (arena : Opened tags (element f.frame.proc.decl op) m id cells) :
    Requires tags f.frame m := by
  intro _ _ _ read
  cases site.symm.trans read
  have facts := history.projects.1 who f atWorker
  have parent : liveAt f.frame.slots f.regs.view = .ok (.reference (.opaque "destinations" id)) := by
    simp [liveAt,facts.view]
  have issue (live : f.held = true) : Ticket f.frame.slots f.regs.view f.regs.ticket id cells := by
    obtain ⟨n,index⟩ := (by simpa [Holds,live] using facts.ticket :
      ∃ w, f.frame.slots[f.regs.ticket]? = some (some (.word w)))
    have actual : f.index = some n.toNat := by simp [Worker.Cursor.index,ticketIndex,index]
    exact ticket_of_history history.projects.2 (empty_covers _) parent
      (show Worker.indices workers who = some n.toNat by simp [Worker.indices,atWorker,actual]) actual
  have rule := Worker.Profile.act verified site true
  have permitted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rule).1).1
  cases op <;> simp [Worker.Registers.acts] at permitted
  case claim =>
    obtain ⟨⟨_,rfl⟩,rfl⟩ := permitted
    exact .claim arena parent
  case fill =>
    obtain ⟨⟨held,rfl⟩,rfl⟩ := permitted
    exact .fill arena (issue held)
  case cancel =>
    obtain ⟨⟨held,rfl⟩,rfl⟩ := permitted
    exact .cancel arena (issue held)

theorem Access.joined {id : Nat} {f : Machine.Frame}
    (history : Worker.Schedule id n workers actors fills cells) (joined : ∀ w, workers w = none)
    (site : f.proc.code[f.pc]? = some (.step (.destination (.finish dst src)) y z))
    (parent : liveAt f.slots src = .ok (.opaque "destinations" id))
    (arena : Opened tags (element f.proc.decl (.finish dst src)) m id cells) :
    Requires tags f m := by
  intro _ _ _ read
  cases site.symm.trans read
  refine .finish arena parent ?_
  intro held
  obtain ⟨_,index⟩ := Array.mem_iff_getElem?.mp held
  obtain ⟨w,ticket⟩ := history.in_flight.claimed index
  simp [Worker.indices,joined] at ticket

end Vive.Core.Reference.Ownership.Arena
