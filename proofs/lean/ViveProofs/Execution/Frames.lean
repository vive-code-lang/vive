-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Sound

/-!
# Frames and loan origins during calls (VC-002, VC-004, VC-005)

An activation's flow facts describe its slots relative to the arguments it
received on entry. A suspended caller retains this relation at the call site,
with the delegated slots vacated. The argument frame for its child comes from
that same call, including any prepared byte windows.
-/

namespace ViveProofs.Execution

open Vive.Core Reference FrameOccupancy.Composition
open Machine (Frame Continuation)

/-- Facts about one activation, relative to its actual arguments. -/
structure Activation (source : Program) (p : Checked) (policy : RunPolicy)
    (args : Slots) (f : Frame) : Prop where
  inputs : Inputs p.records f.proc.decl args
  path : Provider.History p policy (Supply p.records) f.proc (entrySlots f.proc args) f.pc f.slots
  facts : ∃ rows, Check.flowStates source f.proc.decl f.proc.code p.withoutErr (CallFrame.infer p) = .ok rows ∧
    Matches p.records args (factsAt p.records f.proc.decl rows f.pc) f.slots

/-- A loan based on argument `j` is attached to that value of this invocation.
    The anchoring premise covers loans already present inside input aggregates. -/
theorem Activation.anchored {i : Nat} (here : Activation source p policy args f)
    (checked : Check.flowStates source f.proc.decl f.proc.code p.withoutErr (CallFrame.infer p) = .ok rows)
    (loan : (factsAt p.records f.proc.decl rows f.pc)[i]! = .loan (bases p.records f.proc.decl j) shape)
    (input : Anchored f.proc.decl args j) :
    ∃ v, f.slots[i]! = some v ∧ Shaped p.records shape v ∧ Attached args[j]! v := by
  obtain ⟨_, check, matched⟩ := here.facts
  cases Except.ok.inj (check.symm.trans checked)
  have slot := matched.slot i
  rw [loan] at slot
  obtain ⟨v, present, typed, bound⟩ := slot
  exact ⟨v, present, typed, bound _ input.sources⟩

/-- The outermost activation starts with the supplied entry arguments. Each
    nested activation starts with the exact arguments prepared by its caller.
    Its capture splits ownership with the saved frame and can rejoin it on
    either declared return. -/
inductive FrameStack (source : Program) (p : Checked) (policy : RunPolicy)
    (root : CheckedProc) (args : Slots) : Slots → Frame → List Continuation → Prop where
  | root (here : Activation source p policy args ⟨root, pc, slots⟩) :
      FrameStack source p policy root args args ⟨root, pc, slots⟩ []
  | push (caller : FrameStack source p policy root args incoming ⟨proc, pc, slots⟩ stack)
      (site : proc.code[pc]? = some (.step (.call name ts xs ws) yes no))
      (prepared : prepareCall slots xs ws = .ok (some (actual, parents)))
      (found : p.findProc? name = some child)
      (ordinary : child.decl.nativeLeaf.isSome = false)
      (transfer : Ownership.Capture p.records child.decl slots xs actual parents)
      (here : Activation source p policy actual ⟨child, dst, values⟩) :
      FrameStack source p policy root args actual ⟨child, dst, values⟩
        (⟨⟨proc, pc, moveArgs slots xs⟩, xs, parents, yes, no⟩ :: stack)

theorem FrameStack.active {root : CheckedProc} (stacked : FrameStack source p policy root args incoming f ks) :
    Activation source p policy incoming f := by
  cases stacked <;> assumption

/-- At each suspended call, precisely the delegated slots were cleared.
    The rest still have their pre-call facts, including the origin of any loan. -/
theorem FrameStack.parked {root : CheckedProc} (stacked : FrameStack source p policy root args incoming f stack) :
    ∀ k ∈ stack, ∃ actual full, Activation source p policy actual { k.caller with slots := full } ∧
      ∀ i : Nat, k.caller.slots[i]! = if i ∈ k.args then none else full[i]! := by
  induction stacked with
  | root => simp
  | push caller _ _ _ _ _ _ ih =>
    intro k member
    rcases List.mem_cons.mp member with rfl | earlier
    · refine ⟨_, _, caller.active, fun i => ?_⟩
      simp only [CallInventory.value_eq_join]
      exact CallCustody.saved_slot _ _ i
    · exact ih k earlier

private theorem savedFrames (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Inputs p.records root.decl args)
    (saved : Provider.SavedPath p policy (Supply p.records) root (entrySlots root args) proc start stack)
    (path : Provider.History p policy (Supply p.records) proc start pc slots) :
    ∃ actual, entrySlots proc actual = start ∧ FrameStack source p policy root args actual ⟨proc, pc, slots⟩ stack := by
  induction saved generalizing pc slots with
  | root => exact ⟨args, rfl, .root ⟨inputs, path, suppliedHistory cert resolved inputs path⟩⟩
  | push prior callerPath site prepared found ordinary ih =>
    obtain ⟨_, _, caller⟩ := ih callerPath
    have current : Provider.Current p policy (Supply p.records) root (entrySlots root args) ⟨_, _, _⟩ _ :=
      ⟨_, prior, callerPath⟩
    rw [← Checked.findProc?_eq] at found
    obtain ⟨callee⟩ := cert.forChild resolved inputs current site found ordinary
    have transfer := cert.called resolved inputs current site (by rw [Machine.findProc, found]) prepared
    exact ⟨_, rfl, .push caller site prepared found ordinary transfer
      ⟨transfer.typed, path, suppliedHistory callee found transfer.typed path⟩⟩

private theorem FrameStack.saved {root : CheckedProc} (stacked : FrameStack source p policy root args incoming f stack) :
    Provider.SavedPath p policy (Supply p.records) root (entrySlots root args) f.proc (entrySlots f.proc incoming) stack := by
  induction stacked with
  | root => exact .root
  | push caller site prepared hit ordinary _ _ ih =>
    exact .push ih caller.active.path site prepared (by simpa using hit) ordinary

/-- For any particular active invocation and argument frame, the stack
    specification describes exactly its reference histories. -/
theorem frameStack_iff (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Inputs p.records root.decl args) :
    FrameStack source p policy root args actual f stack ↔
      Provider.SavedPath p policy (Supply p.records) root (entrySlots root args) f.proc (entrySlots f.proc actual) stack ∧
      Provider.History p policy (Supply p.records) f.proc (entrySlots f.proc actual) f.pc f.slots := by
  constructor
  · intro valid
    exact ⟨valid.saved, valid.active.path⟩
  · rintro ⟨saved, path⟩
    obtain ⟨incoming, entry, valid⟩ := savedFrames cert resolved inputs saved path
    unfold entrySlots at entry
    cases Array.append_inj_left' entry (by simp)
    exact valid

/-- Frame stacks with their active invocation's arguments hidden. -/
def Frames (source : Program) (p : Checked) (policy : RunPolicy)
    (root : CheckedProc) (args : Slots) (f : Frame) (stack : List Continuation) : Prop :=
  ∃ actual, FrameStack source p policy root args actual f stack

theorem frames (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Inputs p.records root.decl args)
    (current : Provider.Current p policy (Supply p.records) root (entrySlots root args) f stack) :
    Frames source p policy root args f stack := by
  obtain ⟨_, saved, path⟩ := current
  obtain ⟨actual, _, result⟩ := savedFrames cert resolved inputs saved path
  exact ⟨actual, result⟩

end ViveProofs.Execution
