-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Incoming.Progress
import ViveProofs.Renderer.Workers.Execution

namespace ViveProofs.Renderer.Objects.Incoming
open Vive Core Reference Native ObjectC.Incoming
open C.Objects.Machine (Status Bases)
open ObjectC.Machine (InitialCells Cells)
open FrameOccupancy.Composition (Inputs)
open Interleaving (Addresses Confined)
variable {p : Checked} {u : C.TranslationUnit} {im : Image p root sym u}

def Outcome (im : Image p root sym u) (policy : RunPolicy) (f : Addresses) (base : Bases) (before : Memory)
    (result : Nat → Result (Machine.Stop × Memory)) : Status → Prop
  | .undefined | .fault .. => False
  | .running frame => ∃ pc s m, frame.label = C.label pc ∧ frame.heap = m.regions ∧
      State im.scope f base m s frame.slots ∧ Confined (other f) before m ∧
      ∀ more, result more = Machine.exec p policy more ⟨im.proc,pc,s⟩ [] m
  | .returned ok c heap => ∃ s m, (∀ more, result more = .ok (.returned ok s,m)) ∧ heap = m.regions ∧
      State im.scope f base m s c ∧ Confined (other f) before m ∧ Typed.Parameters p.records im.proc.decl (im.proc.decl.liveOnExit ok) s

theorem simulate {initial : Memory} (typed : Core.Typing.WellTyped p root notes)
    (cur : Frame im notes policy f base start pc s c m) (kept : Confined (other f) initial m) (fuel : Nat) :
    Outcome im policy f base initial (fun k => Machine.exec p policy (fuel+k) ⟨im.proc,pc,s⟩ [] m)
      (C.Objects.Incoming.execute im.worker base fuel ⟨C.label pc,c,m.regions⟩) := by
  induction fuel generalizing m s pc c with
  | zero => exact ⟨pc,s,m,rfl,rfl,cur.2.2,kept,by simp⟩
  | succ fuel ih =>
    obtain ⟨_,go,coupled⟩ := progress typed cur
    generalize step : C.Objects.Incoming.step im.worker base ⟨C.label pc,c,m.regions⟩ = next at coupled
    rw [C.Objects.Incoming.successor,step]
    cases coupled with
    | done outputs st =>
      refine ⟨_,_,?_,rfl,st,kept,outputs⟩
      intro n
      simp [Nat.succ_add,Machine.exec,go,bind,Except.bind,pure,Except.pure]
    | next next_ edit =>
      simpa only [Nat.succ_add,Machine.exec,go,bind,Except.bind] using ih next_ (kept.trans edit)

theorem running (typed : Core.Typing.WellTyped p root notes) (cur : Frame im notes policy f base start pc s c m)
    (ran : C.Objects.Incoming.execute im.worker base fuel ⟨C.label pc,c,m.regions⟩ = .running t) :
    ∃ pos vals last, Workers.Prefix p policy fuel (.next ⟨im.proc,pc,s⟩ [] m) (.next ⟨im.proc,pos,vals⟩ [] last) ∧
      t.label = C.label pos ∧ t.heap = last.regions ∧ Frame im notes policy f base start pos vals t.slots last ∧
      Confined (other f) m last := by
  induction fuel generalizing pc m s c with
  | zero => cases ran; exact ⟨pc,s,m,.zero,rfl,rfl,cur,.refl⟩
  | succ k ih =>
    obtain ⟨_,go,coupled⟩ := progress typed cur
    generalize eq : C.Objects.Incoming.step im.worker base ⟨C.label pc,c,m.regions⟩ = next at coupled
    rw [C.Objects.Incoming.successor,eq] at ran
    cases coupled with
    | done => cases ran
    | next next_ kept =>
      obtain ⟨pos,vals,last,steps,label,heap,frame,edit⟩ := ih next_ ran
      exact ⟨pos,vals,last,.step go steps,label,heap,frame,kept.trans edit⟩

structure Entry (im : Image p root sym u) (f : Addresses) (base : Bases) (m : Memory) (s : Slots) (c : Cells) : Prop where
  typed : Inputs p.records im.proc.decl s
  store : InitialCells im.worker.worker.params.length im.scope base m s c
  ready : Ready im.scope f base m s c

theorem Entry.frame (h : Entry im f base m s c) (typed : Core.Typing.WellTyped p root notes) :
    Frame im notes policy f base (entrySlots im.proc s) 0 (entrySlots im.proc s)
      (c ++ Array.replicate im.worker.worker.locals.length none) m := by
  have same := h.store.frame im.entry rfl (by simp [Image.scope,scope,ObjectC.Machine.scope])
  refine ⟨.enter typed (.enter im.named) h.typed,.entry,same,?_⟩
  rw [entry_vacant_locals im.entry.2.2.1]
  intro i v hit
  by_cases arg : i < s.size
  · rw [Array.getElem?_append_left arg] at hit
    rw [Array.getElem?_append_left (by rwa [h.store.size,←h.store.width])]
    exact h.ready hit
  rw [Array.getElem?_append_right (by omega),Array.getElem?_replicate] at hit
  split at hit <;> cases hit

theorem execute (typed : Core.Typing.WellTyped p root notes) (input : Entry im f base m s c) (fuel : Nat) :
    Outcome im policy f base m (fun k => Machine.exec p policy (fuel+k) (Machine.frame im.proc s) [] m)
      (C.Objects.Incoming.run u sym base fuel c m.regions) := by
  simp only [C.Objects.Incoming.run,im.parsed,C.Objects.Machine.initial,im.entry.1]
  exact simulate typed (input.frame typed) .refl fuel

theorem location (typed : Core.Typing.WellTyped p root notes) (input : Entry im f base m s c)
    (ran : C.Objects.Incoming.run u sym base fuel c m.regions = .running t) :
    ∃ pos vals last, Workers.Prefix p policy fuel (.next (Machine.frame im.proc s) [] m) (.next ⟨im.proc,pos,vals⟩ [] last) ∧
      t.label = C.label pos ∧ t.heap = last.regions ∧ Frame im notes policy f base (entrySlots im.proc s) pos vals t.slots last ∧
      Confined (other f) m last := by
  simp only [C.Objects.Incoming.run,im.parsed,C.Objects.Machine.initial,im.entry.1] at ran
  exact running typed (input.frame typed) ran

end ViveProofs.Renderer.Objects.Incoming
