-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Aggregates.Staged
import ViveProofs.ABI.Aggregates.Incoming
import ViveProofs.ABI.Mapped.Bodies.Faults

/-! Relate each budget of the selected original frame to a public
adapter that publishes its stage only for worker status one. -/
namespace ViveProofs.ABI.Aggregates.Signed
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Body.Public (Cell Stage Status)
open ABI.Mapped.Bodies (Rep Holds)
open FrameOccupancy

variable {src low : Checked} {u : Vive.C.TranslationUnit} {sym root : String}
variable (w : Faults.Image src root sym u)

theorem selected : src.findProc? root = some w.group.root.proc :=
  (Inventory.contains w.group.selected).1

def Receipt (stage : Stage) (n : Nat) (result : Logical) (mem : Memory) (old : Option Cell)
    (sourceRun : Result (Stop × Memory)) : Status → Prop
  | .undefined => False
  | .running => sourceRun = .error "value execution exhausted its instruction fuel"
  | .returned false cell => cell = old ∧
      ((∃ slots, sourceRun = .ok (.returned false slots,mem)) ∨ ∃ reason, sourceRun = .ok (.fault reason,mem))
  | .returned true cell => ∃ slots data, sourceRun = .ok (.returned true slots,mem) ∧
      cell = some (stage.cell data) ∧ Rep ⟨src.records,{}⟩ Public.space mem result (some data) slots[n]?.join

private theorem publish {stage : Stage} (live : (n,result) ∈ results w.group.root.proc true)
    (same : ABI.Mapped.Bodies.Faults.Agreement w Public.space mem sourceRun state) :
    Receipt (src := src) stage n result mem old sourceRun (stage.checked n old state) := by
  cases state with
  | undefined => exact same
  | running => exact same
  | trapped => exact ⟨rfl,.inr same⟩
  | returned ok cells =>
    obtain ⟨slots,eq,held⟩ := same
    cases ok
    · exact ⟨rfl,.inl ⟨slots,eq⟩⟩
    have h := held live
    obtain ⟨v,_,got,_⟩ := h.present
    simp only [Stage.checked,Stage.finish,got]
    exact ⟨slots,v,eq,rfl,by rwa [got] at h⟩

variable {svc : Vive.C.Scalar.Foreign.Service σ} {old : Option Cell}

theorem agreement {stage : Stage} (live : (n,result) ∈ results w.group.root.proc true)
    (typed : Composition.Inputs src.records w.group.root.proc.decl args)
    (initial : Holds ⟨src.records,{}⟩ Public.space mem (inputs w.group.root.proc) cells (entrySlots w.group.root.proc args)) :
    let out := stage.invoke n u svc sym cells old st k .one
    out.2 = st ∧ Receipt (src := src) stage n result mem old
      (exec src policy k (frame w.group.root.proc args) [] mem) out.1 :=
  ⟨rfl,publish w live (ABI.Mapped.Bodies.Faults.agreement w typed initial k)⟩

variable {e : Vive.C.Export}

theorem staged (c : Vive.Compiler.Rendered.Aggregates.Staged.Call src low root e .one)
    (typed : Staged.Typed c xs) (ok : Staged.valid c xs) :
    let out := Body.Public.invoke e svc xs old st k
    out.2 = st ∧ Receipt (src := src) c.adapter.stage c.adapter.inputs.length c.result mem old
      (exec src policy k (frame c.worker.group.root.proc (Staged.args c xs)) [] mem) out.1 := by
  rw [Staged.accepted c typed ok]
  exact agreement c.worker c.form.2.2.2 (Staged.inputs c typed) (Staged.initial c typed).2

theorem incoming (c : Vive.Compiler.Rendered.Aggregates.Incoming.Call src low root e .one)
    (typed : Composition.Inputs src.records c.worker.group.root.proc.decl args)
    (initial : Holds ⟨src.records,{}⟩ Public.space mem (inputs c.worker.group.root.proc)
      (c.adapter.supplied f) (entrySlots c.worker.group.root.proc args))
    (ok : c.adapter.admit f = some true) :
    let out := Body.Snapshots.invoke e svc f old st k
    out.2 = st ∧ Receipt (src := src) c.adapter.stage c.adapter.inputs.length c.result mem old
      (exec src policy k (frame c.worker.group.root.proc args) [] mem) out.1 := by
  rw [Incoming.accepted c ok]
  exact agreement c.worker c.form.2.2.1 typed initial

end ViveProofs.ABI.Aggregates.Signed
