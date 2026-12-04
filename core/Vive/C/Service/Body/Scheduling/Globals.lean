-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Tasks

/-!
# Shared library state across C frame binding

Allocating the callee's automatic variables and private banks
keeps the FIFO and transaction ledgers, publication pointers,
and outstanding payloads.
-/
namespace Vive.C.Service.Body.Scheduling

structure Globals where
  libs : Libraries
  tx : Bool
  pending : Option UInt64
  first : Option Nat
  tickets : Nat

def globals (w : World) := Globals.mk w.libraries w.tx w.pending w.first w.tickets

theorem Globals.bound {defs : Definitions} (ran : defs.bindArgs n w args rows reserved seen = some a) :
    globals a.world = globals w := by
  unfold Definitions.bindArgs at ran
  repeat' first
    | solve | cases Option.some.inj ran; rfl
    | obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ran

theorem Globals.entry {defs : Definitions} (ran : defs.start input = some a) :
    globals a.world = globals (setup input) := by
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some.mp ran
  exact Globals.bound ran

end Vive.C.Service.Body.Scheduling
