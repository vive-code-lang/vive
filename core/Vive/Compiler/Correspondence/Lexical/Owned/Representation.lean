-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Run
import Vive.Core.Reference.Typing.Code

/-! The typing certificate identifies every occupied temporary word
as a physical word. Its removal preserves the memory. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned
open Core Reference
open FrameOccupancy.Composition (Inputs source_slot)

private def ordinary : Instr → Bool
  | .step (.destination (.finish ..)) .. => false
  | _ => true

private instance (r : Record) : Decidable r.Form :=
  decidable_of_iff
    ((r.isHostOwned → r.cases.isEmpty) ∧ (r.isHostView → r.isHostOwned = false ∧ r.cases.isEmpty) ∧
     (r.reprC → r.isHostOwned = false ∧ r.cases.isEmpty))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.owned,h.view,h.foreign⟩⟩

def Available (p : Checked) :=
  Typed.Monomorphic p ∧ Typed.MethodArity p ∧ RecordForms p.records ∧ Typed.WordTags p.records ∧
    ∀ q ∈ p.procs, q.code.all ordinary = true

instance (p : Checked) : Decidable (Available p) := by
  unfold Available Typed.Monomorphic Typed.MethodArity RecordForms Typed.WordTags
  infer_instance

theorem Available.noFinish (available : Available p) (typed : Typing.WellTyped p name notes) :
    Typed.NoPoolFinish p name notes := by
  intro q pc dst pool y z reached fetch
  have selected := (Typing.reachable_typed typed reached).1
  have allowed := Array.all_eq_true'.mp (available.2.2.2.2 q selected) _ (Array.mem_of_getElem? fetch)
  contradiction

private theorem shaped (active : Typed.Active p name notes policy q input pc slots) : Inert q slots := by
  intro i v harmless live m
  let ty := (Typing.env p q.decl notes.plan).ty i
  have kind : ty = .word ∨ ty = .bytes ∨ ty = .mutbytes := by
    simpa [ty,borrowedOrWord,Typing.env,Typing.Env.ty,Typing.Env.slot,List.getElem!_eq_getElem?_getD] using harmless
  have seen := (active.physical.slot i).typed v (source_slot live)
  unfold ty at kind
  rcases kind with eq | eq | eq <;> rw [eq] at seen <;> cases seen <;> simp [Reference.release]

theorem Available.inert (available : Available p) (typed : Typing.WellTyped p name notes)
    (lookup : p.findProc? name = some q) (inputs : Inputs p.records q.decl args)
    (supplied : Provider.Supplies p oracle (Typed.Reply p.records)) :
    InertInputs p policy oracle q args m state := by
  intro f stack mem h path
  have concrete : Typed.Instantiated p name notes := available.1.instantiated typed
  obtain ⟨_,active⟩ := Typed.prefix_typed typed (available.2.1.dispatch typed concrete)
    concrete available.2.2.1 available.2.2.2.1 (available.noFinish typed) lookup inputs supplied path
  exact shaped active

end Vive.Compiler.Correspondence.Lexical.Owned

