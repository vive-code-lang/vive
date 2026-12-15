-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Aggregates.Staged
import ViveProofs.ABI.Aggregates.Publication

namespace ViveProofs.ABI.Aggregates.Staged
open Vive.Core Native.MappedC Native.MappedC.Bodies Native.ScalarC.Hosted Reference Reference.Machine
open Vive.Compiler.Rendered.Aggregates.Staged (Call bounds carrier)
open Vive.C
open Vive.C.Mapped.Body.Public
open Vive.C.Scalar.Foreign (Service responses)
open ABI.Mapped.Bodies (Holds Rep)
open Renderer.Optimization (Observation)

variable {src low : Checked} {u : Vive.C.Export} {xs : List Input} {svc : Service σ}
section
variable {test : Vive.C.Scalar.StatusTest} (c : Call src low root u test)

def Typed (xs : List Input) := xs.map Input.ty = c.adapter.inputs.map Scalar.Variable.ty
def valid (xs : List Input) := (bounds c.worker.declaration).all fun (d,i) => (values xs)[i]?.any d.contains
abbrev args (xs : List Input) := Inputs.args c.adapter.inputs.length xs

section
variable (typed : Typed c xs)
include typed

theorem inputs : FrameOccupancy.Composition.Inputs src.records c.worker.declaration (args c xs) := Inputs.arguments typed c.inputs

theorem initial : (args c xs).size = c.worker.context.proc.decl.args.length ∧
    Holds schema Public.space m (Native.MappedC.Bodies.inputs c.worker.context.proc) (supplied xs) (entrySlots c.worker.context.proc (args c xs)) := by
  have size : (args c xs).size = c.adapter.inputs.length+1 := by simp [args,Inputs.args]
  refine ⟨size.trans c.form.2.1.symm,?_⟩
  intro i t member
  obtain ⟨p,hit,rfl⟩ := Option.map_eq_some'.mp (c.form.2.2.1 (i,t) member)
  obtain ⟨x,got,ty⟩ := Inputs.input_at typed hit
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [entrySlots_arg (by omega : i < (args c xs).size)]
  simp only [supplied,got,Option.map_some,carrier,←ty]
  simpa [args,Inputs.args,lt,show i < c.adapter.inputs.length+1 by omega,got] using
    (Inputs.represents (schema := schema) (space := Public.space) (mem := m) x)

private theorem checked :
    Scalar.admitted (Scalar.lookupInputs c.adapter.inputs (values xs)) c.adapter.checks = some (valid c xs) := by
  rw [c.signature.2.2]
  exact Inputs.checked typed c.signature.2.1

theorem rejected (bad : valid c xs = false) :
    invoke u svc xs old st k = (.returned false old,st) := by
  simp [invoke,c.parsed,checked c typed,bad]
  rfl

theorem accepted (ok : valid c xs) :
    invoke u svc xs old st k = c.adapter.stage.invoke c.adapter.inputs.length u.unit svc c.adapter.target (supplied xs) old st k test := by
  simp [invoke,c.parsed,checked c typed,ok,c.status]
  rfl

end
end

variable (c : Call src low root u)

theorem source (s : Surface.Selected input text registry root) (a : Call s.graph low root u) :
    Tuple.Services.Retained s a.adapter.inputs.length 1 policy svc w m st =
      Tuple.Services.Source s.graph root a.adapter.inputs.length 1 policy svc w m st :=
  Tuple.Services.retained s (Public.original a.worker) a.inputs.1

abbrev Receipt := Publication.Receipt c.worker c.adapter.stage c.adapter.inputs.length c.result

variable (typed : Typed c xs) (admit : valid c xs) (sup : Supplies (catalog src) (responses svc))
include typed admit sup

theorem source_to_c
    (src_ : Renderer.Hosted.Original src root policy (responses svc) (args c xs) m st obs endMem last) :
    endMem = m ∧ ∃ k b cell, invoke u svc xs old st k = (.returned b cell,last) ∧ Receipt c m old (.returned b cell) obs := by
  simp only [accepted c typed admit]
  exact Publication.forward c.worker c.form.2.1 c.form.2.2.2 (inputs c typed) (initial c typed) sup src_

theorem c_to_source (hit : invoke u svc xs old st k = (.returned b cell,last)) :
    ∃ obs, Renderer.Hosted.Original src root policy (responses svc) (args c xs) m st obs m last ∧
      Receipt c m old (.returned b cell) obs := by
  rw [accepted c typed admit] at hit
  exact Publication.backward c.worker c.form.2.1 c.form.2.2.2 (inputs c typed) (initial c typed) sup hit

omit admit in
theorem defined : (invoke u svc xs old st k).1 ≠ .undefined := by
  cases ok : valid c xs
  · rw [rejected c typed ok]; intro h; cases h
  rw [accepted c typed ok]
  exact Publication.defined c.worker c.form.2.1 c.form.2.2.2 (inputs c typed) (initial (m := {}) c typed) sup

end ViveProofs.ABI.Aggregates.Staged
