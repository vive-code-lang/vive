-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Preflight
import ViveProofs.Renderer.Workers.Parameters

/-! Bind the ordered incoming C scalars to the integer slots of the
    selected Core procedure. The output and private locals start vacant. -/
namespace ViveProofs.Exports
open Vive.Core Native Native.ScalarC Reference
open Vive.C.Scalar
open Renderer.Workers

def arguments (domains : List IntDomain) (values : List Int) : Slots :=
  let inputs := domains.toArray.mapIdx fun i d => values[i]?.map fun n => integerValue d (intWord n)
  inputs.push none

@[simp] theorem arguments_size : (arguments ds values).size = ds.length + 1 := by simp [arguments]

theorem argument {ds : List IntDomain} {values : List Int} {i : Nat}
    (found : ds[i]? = some d) (arg : values[i]? = some n) :
    (arguments ds values)[i]? = some (some (integerValue d (intWord n))) := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  simp only [arguments, Array.getElem?_push, Array.size_mapIdx, List.size_toArray, inside,
    Nat.ne_of_lt inside, ↓reduceIte, Array.getElem?_mapIdx, List.getElem?_toArray, found, arg]
  rfl

private theorem passed {i : Nat} (held : (arguments ds values)[i]? = some (some v)) : i < ds.length := by
  have inside := (Array.getElem?_eq_some_iff.mp held).1
  rw [arguments_size] at inside
  by_cases before : i < ds.length
  · exact before
  have last : i = ds.length := by omega
  simp [arguments, Array.getElem?_push, last] at held

variable (img : PublicImage p name unit)

theorem input_length : img.adapter.inputs.length = img.inputs.length := by
  simpa using congrArg List.length img.shape.types

theorem parameter_types :
    img.image.definition.worker.params.map Variable.ty =
      img.inputs.map (fun d => CType.fixed d.rep) ++ [img.adapter.result] := by
  have each := congrArg (List.map Prod.fst) img.called.2
  simpa [List.map_map, Function.comp_def, Variable.mode, img.shape.types] using each

theorem result_type :
    ∃ v, img.image.definition.worker.params[img.inputs.length]? = some v ∧ v.ty = img.adapter.result := by
  have result := congrArg (fun l : List CType => l[img.inputs.length]?) (parameter_types img)
  simp [List.getElem?_map] at result
  exact result

private theorem vacant : VacantLocals img.image.proc img.image.proc.decl.locals.length :=
  ⟨rfl,img.shape.vacant⟩

theorem initialized (bound : Carriers img.inputs xs) :
    Initialized img.image.proc (entrySlots img.image.proc (arguments img.inputs xs)) := by
  intro i v slot present
  have mode := img.shape.occupancy (v,i) (List.mem_zipIdx_iff_getElem?.mpr slot)
  have inside : i < img.inputs.length := by simpa [present] using mode.symm
  have found : img.inputs[i]? = some img.inputs[i] := getElem?_pos ..
  obtain ⟨n,num,_⟩ := bound.range i _ found
  have idx : i < (arguments img.inputs xs).size := by simp; omega
  unfold Present
  rw [entry_vacant_locals (vacant img), Array.getElem?_append_left idx]
  exact ⟨_,argument found num⟩

theorem bound_arguments (bound : Carriers img.inputs xs) :
    Arguments img.image.definition.worker (arguments img.inputs xs) xs := by
  have types := parameter_types img
  refine ⟨by simpa using (congrArg List.length types).symm, ?_⟩
  intro i v u decl held
  have inside := passed held
  have found : img.inputs[i]? = some img.inputs[i] := getElem?_pos ..
  obtain ⟨n,num,fit⟩ := bound.range i _ found
  have ty : v.ty = .fixed img.inputs[i].rep := by
    have mapped := congrArg (fun l : List CType => l[i]?) types
    simpa [List.getElem?_map, List.getElem?_append, decl, inside, found] using mapped
  rw [argument found num] at held
  cases held
  rw [ty]
  exact ⟨n, num, fit, stored fit⟩

theorem entered (bound : Carriers img.inputs xs) :
    let w := img.image.definition.worker
    Aligned w w.address (w.storage xs) (entrySlots img.image.proc (arguments img.inputs xs)) :=
  Aligned.enter img.image.certificate.signature (vacant img) (indexed img.image) (bound_arguments img bound)

end ViveProofs.Exports
