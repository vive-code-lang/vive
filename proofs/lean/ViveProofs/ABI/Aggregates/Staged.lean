-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Aggregates.Staged
import ViveProofs.ABI.Aggregates.Publication
import ViveProofs.Exports.Preflight

namespace ViveProofs.ABI.Aggregates.Staged
open Vive.Core Native.MappedC Native.MappedC.Bodies Native.ScalarC.Hosted Reference Reference.Machine
open Vive.Compiler.Rendered.Aggregates.Staged (Call bounds carrier)
open Vive.C
open Vive.C.Mapped.Body.Public
open Vive.C.Scalar.Foreign (Service responses)
open ABI.Mapped.Bodies (Holds Rep)
open Renderer.Optimization (Observation)

private theorem scalar_layout (known : logical ty = some .word) :
    ty.isByteView = false ∧ FrameOccupancy.Composition.layout records ty = .word := by
  unfold logical at known
  split at known <;> try simp only [Option.some.injEq,reduceCtorEq] at known
  · rename_i d
    split at known <;> try contradiction
    rename_i same
    have oct : (d.storage == .octet) = false := by
      generalize d.storage = storage at *
      cases storage with
      | mk rep _ _ => cases same; rfl
    exact ⟨rfl,by simp [FrameOccupancy.Composition.layout,FrameOccupancy.Composition.Layout.integer,oct]⟩
  · exact ⟨rfl,rfl⟩


variable {src low : Checked} {u : Vive.C.Export} {xs : List Input} {svc : Service σ}
variable (c : Call src low root u)

def Typed (xs : List Input) := xs.map Input.ty = c.adapter.inputs.map Scalar.Variable.ty
def valid (xs : List Input) := (bounds c.worker.original.decl).all fun (d,i) => (values xs)[i]?.any d.contains
abbrev args (xs : List Input) := Public.args c.adapter.inputs.length 1 (xs.map Input.bits)
theorem inputs (xs : List Input) : Providers.Inputs c.worker (args c xs) := by
  refine Tuple.framed_inputs c.inputs.1 ?_ _
  intro i v hit
  obtain ⟨role,_,ty⟩ := c.inputs.2 (v,i) (List.mem_zipIdx_iff_getElem?.mpr hit)
  refine ⟨role,fun live => ?_⟩
  rcases ty live with integer | ⟨flag,_⟩
  · exact scalar_layout integer
  · rw [flag]; exact ⟨rfl,rfl⟩

section
variable (typed : Typed c xs)
include typed

private theorem input_at {i : Nat} {p : Scalar.Variable} (v : c.adapter.inputs[i]? = some p) : ∃ x : Input, xs[i]? = some x ∧ x.ty = p.ty := by
  have eq := congrArg (fun ts : List Scalar.CType => ts[i]?) typed
  simp only [List.getElem?_map,v] at eq
  exact Option.map_eq_some'.mp eq

theorem initial : Providers.Initial c.worker.image Public.space m (supplied xs) (args c xs) := by
  refine ABI.Mapped.Words.supplied_frame c.form.2.1 ?_
  intro i t member
  obtain ⟨p,hit,rfl⟩ := Option.map_eq_some'.mp (c.form.2.2.1 (i,t) member)
  obtain ⟨x,got,ty⟩ := input_at c typed hit
  have ⟨inside,at_⟩ := List.getElem?_eq_some_iff.mp got
  refine ⟨(List.getElem?_eq_some_iff.mp hit).1,?_⟩
  simp only [supplied,got,Option.map_some,Vive.Compiler.ValueABI.words,
    getElem!_pos (xs.map Input.bits) i (by simpa using inside),List.getElem_map,at_,carrier,←ty]
  cases x with
  | word => exact .word
  | flag => exact .flag

private theorem checked :
    Scalar.admitted (Scalar.lookupInputs c.adapter.inputs (values xs)) c.adapter.checks = some (valid c xs) := by
  obtain ⟨_,declared,tests⟩ := c.signature
  rw [tests]
  apply Exports.interval_checks
  rintro ⟨domain,i⟩ member
  obtain ⟨types,rep,domainOK⟩ := declared _ member
  obtain ⟨p,found,ty⟩ := Option.map_eq_some'.mp types
  obtain ⟨x,got,_⟩ := input_at c typed found
  have value : (values xs)[i]? = some (x.bits.toNat : Int) := by simp [values,got]
  refine ⟨x.bits.toNat,value,?_,domainOK,?_⟩
  · rw [rep]; exact Renderer.word_range _
  · simp [Renderer.Eval,Scalar.Expr.eval,found,ty,value]

theorem rejected (bad : valid c xs = false) :
    invoke u svc xs old st k = (.returned false old,st) := by
  simp [invoke,c.parsed,checked c typed,bad]
  rfl

theorem accepted (ok : valid c xs) :
    invoke u svc xs old st k = c.adapter.stage.invoke c.adapter.inputs.length u.unit svc c.adapter.target (supplied xs) old st k := by
  simp [invoke,c.parsed,checked c typed,ok]
  rfl

end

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
  exact Publication.forward c.worker c.form.2.1 c.form.2.2.2 (inputs c xs) (initial c typed) sup src_

theorem c_to_source (hit : invoke u svc xs old st k = (.returned b cell,last)) :
    ∃ obs, Renderer.Hosted.Original src root policy (responses svc) (args c xs) m st obs m last ∧
      Receipt c m old (.returned b cell) obs := by
  rw [accepted c typed admit] at hit
  exact Publication.backward c.worker c.form.2.1 c.form.2.2.2 (inputs c xs) (initial c typed) sup hit

omit admit in
theorem defined : (invoke u svc xs old st k).1 ≠ .undefined := by
  cases ok : valid c xs
  · rw [rejected c typed ok]; intro h; cases h
  rw [accepted c typed ok]
  exact Publication.defined c.worker c.form.2.1 c.form.2.2.2 (inputs c xs) (initial (m := {}) c typed) sup

end ViveProofs.ABI.Aggregates.Staged
