-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Active
import ViveProofs.Renderer.Objects.Group.Division
import ViveProofs.Renderer.Views.Group.Access

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Machine (Code Status Block Bases)
variable {q : CheckedProc} {ctx : Scope} {w : Code}

theorem ret (rule : Rule q pc ctx (.ret ok) b) : b = .ret ok := by
  cases rule with
  | plain spec => cases b <;> first | contradiction | cases spec; rfl

theorem jump (rule : Rule q pc ctx (.jump d) b) : b = .jump (C.label d) := by
  cases rule with
  | plain spec => cases b <;> first | contradiction | cases spec; rfl

theorem noFault (rule : Rule q pc ctx .fault b) : False := by
  cases rule with
  | plain spec => cases b <;> contradiction

/-- A reached C block and its reference activation share a complete
    allocation table. Each live slot is represented by its declared
    physical value and every descriptor has its full backing. -/
inductive Coupled (p : Checked) (root : String) (notes : Core.Typing.Notes) (q : CheckedProc)
    (policy : RunPolicy) (start : Slots) (ctx : Scope) (base : Bases) : Reference.Machine.Next → Status → Prop where
  | next (active : Typed.Active p root notes policy q start pc s)
      (history : Reference.History p policy q start pc s) (kept : Match ctx base m s c) :
      Coupled p root notes q policy start ctx base (.next ⟨q,pc,s⟩ [] m) (.running ⟨C.label pc,c,m.regions⟩)
  | done (outputs : Typed.Parameters p.records q.decl (q.decl.liveOnExit ok) s) (kept : Match ctx base m s c) :
      Coupled p root notes q policy start ctx base (.stop (.returned ok s) m) (.returned ok c m.regions)

private theorem evaluated (get : w.fetch lbl = some b) (found : b.eval w.worker.vars c heap base = some out) :
    C.Objects.Machine.step w base ⟨lbl,c,heap⟩ = out := by simp [C.Objects.Machine.step,get,found]

theorem progress (fit : Instructions q p w) (typed : Core.Typing.WellTyped p root notes)
    (call : Typed.Dispatch p root notes) (here : Typed.Active p root notes policy q start pc s)
    (trace : Reference.History p policy q start pc s) (store : Match (scope q p.records w) base m s c) :
    ∃ next, Reference.Machine.advance p policy ⟨q,pc,s⟩ [] m = .ok next ∧
      Coupled p root notes q policy start (scope q p.records w) base next
        (C.Objects.Machine.step w base ⟨C.label pc,c,m.regions⟩) := by
  obtain ⟨_,_,ins,selected,_,_,_⟩ := Typed.site typed here.position.reached
  obtain ⟨b,found,rule⟩ := fit.site selected
  cases ins with
  | fault => cases rule with | ordinary r => exact (noFault r).elim
  | ret ok =>
    cases rule; rename_i rule
    rw [ret rule] at found
    refine ⟨.stop (.returned ok s) m,by simp [Reference.Machine.advance,selected,pure,Except.pure],?_⟩
    simp only [C.Objects.Machine.step,found,Option.some_bind,Block.eval,Option.getD_some]
    exact .done (here.outputs typed selected) store
  | jump dst =>
    cases rule; rename_i rule
    rw [jump rule] at found
    refine ⟨.next ⟨q,dst,s⟩ [] m,by simp [Reference.Machine.advance,selected,pure,Except.pure],?_⟩
    simp only [C.Objects.Machine.step,found,Option.some_bind,Block.eval,Option.getD_some]
    exact .next (here.jump typed call selected) (.jump trace selected) store
  | step op y n =>
    obtain ⟨effect,ran,act⟩ := Views.activeStep (m := m) (activeClause rule) typed call here selected
    have label : (if effect.ok then C.label y else C.label n) = C.label (if effect.ok then y else n) := by split <;> rfl
    have run : ∃ vals, b.eval w.worker.vars c m.regions base = some (.running ⟨C.label (if effect.ok then y else n),vals,effect.mem.regions⟩) ∧
        Match (scope q p.records w) base effect.mem effect.slots vals := by
      cases rule with
      | ordinary h =>
        obtain ⟨vals,step,kept,_⟩ := transfer store trace typed here selected h ran
        rw [label] at step
        exact ⟨vals,step,kept⟩
      | divides ok =>
        obtain ⟨vals,mem,step,kept,_⟩ := Group.division (StoredWord.Plan.upper_on_visit _ trace.toRaw) store ok ran
        rw [mem]
        exact ⟨vals,step,kept⟩
      | single named plan pass =>
        let path : ViewC.Group.StagedPath p policy q start pc s := .lift trace
        have size : start.size = q.decl.slots.length := by rw [←path.frame_size,store.width]; simp [scope]
        obtain ⟨bounds,width,h,inside,fits⟩ := pass
        obtain ⟨vals,step,kept,_⟩ := Group.single store h
          (fun skip => Views.Group.positionOnPath plan named .root path size (inside skip))
          (fun skip => Views.Group.narrowOnPath plan path (fits skip)) ran
        rw [label] at step
        exact ⟨vals,step,kept⟩
    obtain ⟨src,step,matched⟩ := run
    rw [evaluated found step]
    exact ⟨_,Reference.Library.advance_step selected ran,.next act (.op trace selected ran) matched⟩

end ViveProofs.Renderer.Objects
