-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Bodies.Execution
import ViveProofs.ABI.Mapped.Bodies.Ordered.Steps

/-! Source instructions and versioned C blocks take one step together.
The invariant records the precise physical label, current Core
program counter and any facts of the active loop. -/
namespace ViveProofs.ABI.Mapped.Bodies.Ordered
open Vive.Core Native.MappedC.Bodies Native.MappedC.Bodies.Ordered
open Vive.C.Mapped
open Body (Cells Vars Space Span Gate Region Iteration Updates Branch Block)

open Reference Reference.Machine
variable {u : Inventory} {key : Key} {space : Space} {mem : Memory} {policy : RunPolicy}

private theorem sending (route : Closed table out) (next : Follows out point) :
    ∃ mode, (point.label,mode) ∈ table ∧ Sound mode point.cells := by
  obtain ⟨m,hit,valid⟩ := next
  obtain ⟨v,lookup,ok⟩ := someOfAny (route _ hit)
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
  exact ⟨v,by rw [eq]; simp,valid.give (of_decide_eq_true ok)⟩

private theorem stepped {w : Body.Function} {x next : Body.Point} (hit : w.fetch x.label = some b)
    (ran : b.execute space x.cells w.vars = some next) :
    Body.step space defs w x [] = .running w next [] := by
  cases b <;> first | contradiction | simp [Body.step,hit,ran]

private theorem returned (bit : Bool) (cells : Cells) (n : Nat) :
    Body.run space defs n (.returned bit cells) = .returned bit cells := by cases n <;> rfl

private theorem forward (cert : Native.MappedC.Bodies.Ordered.Certificate u key) (fuel : Nat)
    {pc : Nat} {slots : Slots} {pt : Body.Point} {mode : Mode}
    (at_ : position pt.label = pc) (path : Path cert.root policy pc slots)
    (member : (pt.label,mode) ∈ cert.table) (scope : Sound mode pt.cells)
    (size : slots.size = cert.root.proc.decl.slots.length)
    (rel : Holds u.schema space mem (cert.root.row pc) pt.cells slots) :
    Status u.schema cert.root.proc space mem (exec u.graph policy fuel ⟨cert.root.proc,pc,slots⟩ [] mem)
      (Body.run space u.unit fuel (.running cert.root.worker pt [])) := by
  induction fuel generalizing pc slots pt mode with
  | zero => rfl
  | succ n ih =>
    obtain ⟨op,block,src,dst,checked,flow⟩ := cert.sites _ member
    simp only [at_] at src checked
    cases checked with
    | ret valid =>
      rw [Body.run,Body.step,dst]
      simp only [Body.finish,returned]
      exact ⟨_,by simp [exec,advance,src,bind,Except.bind,pure,Except.pure],rel.restrict valid⟩
    | run checked paired =>
      obtain ⟨pre,live,move_⟩ := prepare_step rel scope paired
      obtain ⟨j,next,cells,⟨ref,visit⟩,cold,valid,len,full⟩ :=
        transition (p := u.graph) (stack := []) size live src path checked
      obtain ⟨step,ran,eq,next_⟩ := move_ _ cold
      obtain ⟨domain,inside,known⟩ := sending flow next_
      have id : canonical step.label = Vive.C.label j := congrArg Body.Point.label eq
      have actual : position step.label = j := by
        rw [position,id,cert.start.2.2.2.2 _ (Context.considered valid)]
      have val : step.cells = cells := congrArg Body.Point.cells eq
      rw [← val] at full
      rw [exec,ref,Body.run,stepped dst ran]
      exact ih actual (path.next visit) inside known len full

theorem agreement (cert : Native.MappedC.Bodies.Ordered.Certificate u key)
    (size : args.size = cert.root.proc.decl.args.length)
    (entry : Holds u.schema space mem (inputs cert.root.proc) cells (entrySlots cert.root.proc args)) (fuel : Nat) :
    Status u.schema cert.root.proc space mem (exec u.graph policy fuel (frame cert.root.proc args) [] mem)
      (Body.run space u.unit fuel (Body.start u.unit key.2 cells)) := by
  have len := entrySlots_width size
  rw [Body.start,(Inventory.contains cert.selected).2]
  exact forward cert fuel cert.start.1 (.enter len) cert.start.2.1 .outside len (entry.restrict cert.start.2.2.2.1.2)

end ViveProofs.ABI.Mapped.Bodies.Ordered
