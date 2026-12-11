-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Progress
import ViveProofs.Renderer.Workers.Execution

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Machine (Code Status Block Bases)
open Reference.FrameOccupancy.Composition (Inputs)
variable {p : Checked} {q : CheckedProc} {w : Code}

/-- At a fuel limit the C activation identifies an exact reference
    continuation for any further fuel. At return the status, heap,
    and each live source value agree. -/
def Outcome (p : Checked) (q : CheckedProc) (policy : RunPolicy) (w : Code) (base : Bases)
    (result : Nat → Result (Reference.Machine.Stop × Memory)) : Status → Prop
  | .undefined | .fault .. => False
  | .running f => ∃ pc s m, f.label = C.label pc ∧ f.heap = m.regions ∧
      Match (scope q p.records w) base m s f.slots ∧
      ∀ more, result more = Reference.Machine.exec p policy more ⟨q,pc,s⟩ [] m
  | .returned ok c heap => ∃ s m, (∀ more, result more = .ok (.returned ok s,m)) ∧ heap = m.regions ∧
      Typed.Parameters p.records q.decl (q.decl.liveOnExit ok) s ∧ Match (scope q p.records w) base m s c

theorem simulate (fit : Instructions q p.records w) (typed : Core.Typing.WellTyped p root notes)
    (call : Typed.Dispatch p root notes) (here : Typed.Active p root notes policy q start pc s)
    (trace : Reference.History p policy q start pc s) (store : Match (scope q p.records w) base m s c) (fuel : Nat) :
    Outcome p q policy w base (fun k => Reference.Machine.exec p policy (fuel+k) ⟨q,pc,s⟩ [] m)
      (C.Objects.Machine.execute w base fuel ⟨C.label pc,c,m.regions⟩) := by
  induction fuel generalizing m s pc c with
  | zero => exact ⟨pc,s,m,rfl,rfl,store,by simp⟩
  | succ fuel ih =>
    obtain ⟨_,go,coupled⟩ := progress fit typed call here trace store
    generalize step : C.Objects.Machine.step w base ⟨C.label pc,c,m.regions⟩ = next at coupled
    rw [C.Objects.Machine.execute,step]
    cases coupled with
    | done outputs st =>
      refine ⟨_,_,?_,rfl,outputs,st⟩
      intro n
      simp [Nat.succ_add,Reference.Machine.exec,go,bind,Except.bind,pure,Except.pure]
    | next now path cur =>
      simpa only [Nat.succ_add,Reference.Machine.exec,go,bind,Except.bind] using ih now path cur

/-- While the target is running, its location, live cells and heap
    describe the state at exactly the same instruction count in the
    reference machine. -/
theorem running (fit : Instructions q p.records w) (typed : Core.Typing.WellTyped p root notes)
    (call : Typed.Dispatch p root notes) (here : Typed.Active p root notes policy q start pc s)
    (trace : Reference.History p policy q start pc s) (store : Match (scope q p.records w) base m s c)
    (ran : C.Objects.Machine.execute w base fuel ⟨C.label pc,c,m.regions⟩ = .running f) :
    ∃ pos vals last, Workers.Prefix p policy fuel (.next ⟨q,pc,s⟩ [] m) (.next ⟨q,pos,vals⟩ [] last) ∧
      f.label = C.label pos ∧ f.heap = last.regions ∧ Match (scope q p.records w) base last vals f.slots := by
  induction fuel generalizing pc m s c with
  | zero => cases ran; exact ⟨pc,s,m,.zero,rfl,rfl,store⟩
  | succ k ih =>
    obtain ⟨_,go,coupled⟩ := progress fit typed call here trace store
    generalize eq : C.Objects.Machine.step w base ⟨C.label pc,c,m.regions⟩ = next at coupled
    rw [C.Objects.Machine.execute,eq] at ran
    cases coupled with
    | done => cases ran
    | next now path kept =>
      obtain ⟨pos,vals,last,steps,ok⟩ := ih now path kept ran
      exact ⟨pos,vals,last,.step go steps,ok⟩

def Entry (im : Image p root sym u) (base : Bases) (m : Memory) (s : Slots) (c : Cells) :=
  Inputs p.records im.proc.decl s ∧ InitialCells im.worker.worker.params.length (scope im.proc p.records im.worker) base m s c

/-- Run the named worker from its parsed entry. The representation
    relation is required only on the initial arguments and regions.
    Matching initialized locals follow from the verified prologue. -/
theorem worker (im : Image p root sym u) (typed : Core.Typing.WellTyped p root notes)
    (input : Entry im base m s c) (fuel : Nat) :
    Outcome p im.proc policy im.worker base
      (fun k => Reference.Machine.exec p policy (fuel+k) (Reference.Machine.frame im.proc s) [] m)
      (C.Objects.Machine.run u sym base fuel c m.regions) := by
  have init := input.2.frame im.fits.entry rfl (by simp [scope])
  simp only [C.Objects.Machine.run,im.parsed,C.Objects.Machine.initial,im.fits.entry.1]
  exact simulate im.fits.code typed (dispatch im.named im.fits.code) (.enter typed (.enter im.named) input.1) .entry init fuel

variable {result : Nat → Result (Reference.Machine.Stop × Memory)}

theorem Outcome.defined (ok : Outcome p q policy w base result c) : c ≠ .undefined := by
  rintro rfl; exact ok

theorem Outcome.finished (ok : Outcome p q policy w base result c) (done : result 0 = .ok (.returned flag s,m)) :
    ∃ values, c = .returned flag values m.regions ∧ Match (scope q p.records w) base m s values := by
  cases c with
  | undefined | fault => contradiction
  | running f =>
    obtain ⟨_,_,_,_,_,_,more⟩ := ok
    rw [more 0] at done
    cases done
  | returned ok_ vals heap =>
    obtain ⟨s',m',more,rfl,_,match_⟩ := ok
    cases (more 0).symm.trans done
    exact ⟨_,rfl,match_⟩

theorem Outcome.returned (ok : Outcome p q policy w base result (.returned flag values heap)) :
    ∃ s m, result 0 = .ok (.returned flag s,m) ∧ heap = m.regions ∧
      Typed.Parameters p.records q.decl (q.decl.liveOnExit flag) s ∧ Match (scope q p.records w) base m s values := by
  obtain ⟨s,m,more,match_⟩ := ok
  exact ⟨s,m,more 0,match_⟩

end ViveProofs.Renderer.Objects
