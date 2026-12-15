-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Aggregates.Staged
import ViveProofs.ABI.Tuple.Optimization
import ViveProofs.Exports.Preflight

namespace ViveProofs.ABI.Aggregates.Inputs
open Vive.Core Native.MappedC Reference
open Vive.C
open Vive.C.Mapped.Body.Public (Input values)
open Vive.Compiler.Rendered.Aggregates.Staged (InputFrame Declared tests)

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

theorem framed (frame : InputFrame d vs n k) (bits : Vive.Compiler.ValueABI.Words) :
    FrameOccupancy.Composition.Inputs records d (Vive.Compiler.ValueABI.entryArgs n (n+k) bits) := by
  refine Tuple.framed_inputs frame.1 ?_ _
  intro i v hit
  obtain ⟨role,_,ty⟩ := frame.2 (v,i) (List.mem_zipIdx_iff_getElem?.mpr hit)
  refine ⟨role,fun live => ?_⟩
  rcases ty live with integer | ⟨flag,_⟩
  · exact scalar_layout integer
  · rw [flag]; exact ⟨rfl,rfl⟩

variable {xs : List Input} {vs : List Scalar.Variable} (typed : xs.map Input.ty = vs.map Scalar.Variable.ty)
include typed

theorem input_at {i : Nat} {p : Scalar.Variable} (v : vs[i]? = some p) : ∃ x : Input, xs[i]? = some x ∧ x.ty = p.ty := by
  have eq := congrArg (fun ts : List Scalar.CType => ts[i]?) typed
  simp only [List.getElem?_map,v] at eq
  exact Option.map_eq_some'.mp eq

theorem checked (declared : Declared vs rows) :
    Scalar.admitted (Scalar.lookupInputs vs (values xs)) (tests rows) =
      some (rows.all fun (d,i) => (values xs)[i]?.any d.contains) := by
  apply Exports.interval_checks
  rintro ⟨domain,i⟩ member
  obtain ⟨types,rep,domainOK⟩ := declared _ member
  obtain ⟨p,found,ty⟩ := Option.map_eq_some'.mp types
  obtain ⟨x,got,_⟩ := input_at typed found
  have value : (values xs)[i]? = some (x.bits.toNat : Int) := by simp [values,got]
  refine ⟨x.bits.toNat,value,?_,domainOK,?_⟩
  · rw [rep]; exact Renderer.word_range _
  · simp [Renderer.Eval,Scalar.Expr.eval,found,ty,value]

end ViveProofs.ABI.Aggregates.Inputs
