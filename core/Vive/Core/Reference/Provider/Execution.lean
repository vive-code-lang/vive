-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.History
import Vive.Core.Reference.InstructionStep

namespace Vive.Core.Reference.Provider
open Machine

/-- When a native leaf returns, it supplies the declared part of the
    transition needed by the caller proof. Ordinary instructions never
    consult this assumption. -/
def Supplies (p : Checked) (oracle : Oracle σ) (supplied : Supply) :=
  ∀ name callee leaf, findProc p name = .ok callee → callee.decl.nativeLeaf = some leaf →
    ∀ args m state out next, oracle leaf args m state out next → supplied callee.decl args out.ok out.slots

theorem resolved (found : findProc p name = .ok q) :
    p.procs.find? (·.decl.name == name) = some q := by
  unfold findProc at found
  split at found <;> rename_i hit <;> cases found
  rwa [Checked.findProc?_eq] at hit

inductive SavedPath (p : Checked) (policy : RunPolicy) (supplied : Supply) (root : CheckedProc) (initial : Slots) :
    CheckedProc → Slots → List Continuation → Prop where
  | root : SavedPath p policy supplied root initial root initial []
  | push (outer : SavedPath p policy supplied root initial proc start stack)
      (prior : History p policy supplied proc start pc s) (instr : proc.code[pc]? = some (.step (.call name types args windows) yes no))
      (prepared : prepareCall s args windows = .ok (some (values,parents)))
      (found : p.procs.find? (·.decl.name == name) = some callee)
      (ordinary : callee.decl.nativeLeaf.isSome = false) :
      SavedPath p policy supplied root initial callee (entrySlots callee values)
        (Machine.Frame.save ⟨proc,pc,s⟩ args parents yes no :: stack)

def Current (p : Checked) (policy : RunPolicy) (supplied : Supply) (root : CheckedProc) (initial : Slots)
    (f : Frame) (stack : List Continuation) :=
  ∃ start, SavedPath p policy supplied root initial f.proc start stack ∧ History p policy supplied f.proc start f.pc f.slots

theorem SavedPath.transport {root : CheckedProc} (saved : SavedPath p policy provided root input q start stack)
    (allow : Supply.Implies provided accepted) : SavedPath p policy accepted root input q start stack := by
  induction saved with
  | root => exact .root
  | push _ path site prep found leaf prior => exact .push prior (path.transport allow) site prep found leaf

theorem Current.transport (now : Current p policy provided root input f stack) (allow : Supply.Implies provided accepted) :
    Current p policy accepted root input f stack := by
  obtain ⟨s,saved,path⟩ := now
  exact ⟨s,saved.transport allow,path.transport allow⟩

def validNext (p : Checked) (policy : RunPolicy) (supplied : Supply) (root : CheckedProc) (initial : Slots) : Next → Prop
  | .next f stack _ => Current p policy supplied root initial f stack
  | .stop (.returned ok slots) _ => ∃ pc, History p policy supplied root initial pc slots ∧ root.code[pc]? = some (.ret ok)
  | .stop (.fault _) _ => True

theorem Step.valid (supply : Supplies p oracle supplied) (current : Current p policy supplied root initial f stack)
    (step : Step p policy oracle f stack m state next final) : validNext p policy supplied root initial next := by
  obtain ⟨start,saved,prior⟩ := current
  cases step with
  | foreign call =>
    cases call with
    | dispatch site prepared found native ran =>
      exact ⟨_,saved,History.native prior site prepared (resolved found) native (supply _ _ _ found native _ _ _ _ _ ran)⟩
  | ordinary stepped =>
    cases InstructionStep.observed stepped with
    | fault _ => trivial
    | jump site => exact ⟨_,saved,History.jump prior site⟩
    | op site ran => exact ⟨_,saved,History.op prior site ran⟩
    | refused site refused => exact ⟨_,saved,History.windowRefused prior site refused⟩
    | call site prepared found ordinary => exact ⟨_,SavedPath.push saved prior site prepared found ordinary,History.entry⟩
    | ret site =>
      cases saved with
      | root => exact ⟨_,prior,site⟩
      | push outer previous call prepared found _ => exact ⟨_,outer,History.call previous call prepared found prior site⟩

theorem Execution.valid (path : Execution p policy oracle f stack m state result mem final)
    (supply : Supplies p oracle supplied) (current : Current p policy supplied root initial f stack) :
    validNext p policy supplied root initial (.stop result mem) := by
  induction path with
  | stop last => exact last.valid supply current
  | next first _ ih => exact ih (first.valid supply current)

/-- Project the actual provider-extended execution onto the root's graph.
    A caller theorem over these histories now applies to nested calls. -/
theorem Execution.history (supply : Supplies p oracle supplied)
    (done : Execution p policy oracle (frame root args) [] m state (.returned ok slots) mem final) :
    ∃ pc, History p policy supplied root (entrySlots root args) pc slots ∧ root.code[pc]? = some (.ret ok) :=
  done.valid supply ⟨_,.root,.entry⟩

end Vive.Core.Reference.Provider
