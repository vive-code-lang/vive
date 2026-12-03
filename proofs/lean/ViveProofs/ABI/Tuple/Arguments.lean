-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Rendered
import ViveProofs.ABI.Tuple.Publication
import ViveProofs.Renderer.Workers.Parameters
import ViveProofs.Renderer.Workers.WordStorage

/-! The wrapper passes each public word to its matching worker
parameter and supplies a fresh home for each result. -/
namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar
open Vive.Core Reference
open Vive.Compiler.ValueABI (entryArgs)
open Vive.Compiler.ValueABI.Rendered (Body)
open Renderer.Workers

theorem args_at (w : Vive.Compiler.ValueABI.Words) (i : Nat) (h : i < n) :
    (args w n)[i]? = some ((w i).toNat : Int) := by simp [args,h,List.getElem_range]

theorem input_at (w : Vive.Compiler.ValueABI.Words) (i : Nat) (h : i < n) :
    (entryArgs n (n+k) w)[i]? = some (some (.word (w i))) := by
  simp [entryArgs, h,show i < n+k by omega]

variable (s : Shape a symbol value n k tests) (body : Body a n k graph root unit mode family vacantOnRefusal)

include s body in
theorem param_types :
    body.image.definition.worker.params.map Variable.ty = List.replicate (n+k) .u64 := by
  have given := congrArg (List.map Prod.fst) body.called.2
  simp only [List.map_append,List.map_map,List.map_replicate] at given
  change _ = a.inputs.map Variable.ty ++ List.replicate a.count CType.u64 at given
  rw [s.inputs,s.outputs,List.replicate_append_replicate] at given
  exact given

include s body in
theorem param_type {i : Nat} (h : i < n+k) :
    ∃ v, body.image.definition.worker.params[i]? = some v ∧ v.ty = .u64 := by
  have hit := congrArg (fun xs : List CType => xs[i]?) (param_types s body)
  simpa [List.getElem?_map, h] using hit

include body in
private theorem vacant : VacantLocals body.image.proc body.image.proc.decl.locals.length :=
  ⟨rfl, List.all_eq_true.mpr fun v hit => (body.vacant v hit).2⟩

include body in
theorem initialized (w : Vive.Compiler.ValueABI.Words) :
    Initialized body.image.proc (entrySlots body.image.proc (entryArgs n (n+k) w)) := by
  intro i v hit live
  simp only [Proc.slots] at hit
  let d := body.image.proc.decl
  by_cases formal : i < d.args.length
  · rw [List.getElem?_append_left formal] at hit
    have mode := (body.frame.2 (v,i) (List.mem_zipIdx_iff_getElem?.mpr hit)).2.1
    have prior : i < n := by simpa [live] using mode.symm
    unfold Present
    rw [entry_vacant_locals (vacant body),Array.getElem?_append_left (by simp [entryArgs]; omega)]
    exact ⟨_,input_at w i prior⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_gt formal)] at hit
    have no := (body.vacant v (List.mem_of_getElem? hit)).1
    simp [live] at no

include s body in
theorem supplied (w : Vive.Compiler.ValueABI.Words) :
    Arguments body.image.definition.worker (entryArgs n (n+k) w) (args w n) := by
  have size := congrArg List.length (param_types s body)
  simp only [List.length_map,List.length_replicate] at size
  refine ⟨by simp [size,entryArgs],?_⟩
  intro i v u known live
  have bound := (List.getElem?_eq_some_iff.mp known).1
  rw [size] at bound
  have inside : i < n := by
    by_cases out : i < n
    · exact out
    · simp [entryArgs,bound,out] at live
  obtain ⟨_,found,ty⟩ := param_type s body bound
  cases Option.some.inj (found.symm.trans known)
  rw [input_at w i inside] at live
  cases live
  rw [ty]
  exact ⟨_, args_at w i inside, Renderer.word_range (w i), payload_word (w i)⟩

include s body in
theorem aligned_as (sig : Native.ScalarC.Workers.Signature body.image.proc body.image.definition.worker) (w : Vive.Compiler.ValueABI.Words) :
    let worker := body.image.definition.worker
    Aligned worker worker.address (worker.storage (args w n)) (entrySlots body.image.proc (entryArgs n (n+k) w)) :=
  Aligned.enter sig (vacant body) (indexed body.image) (supplied s body w)

theorem aligned (s : Shape a symbol value n k tests) (body : Body a n k graph root unit mode) (w : Vive.Compiler.ValueABI.Words) :
    let worker := body.image.definition.worker
    Aligned worker worker.address (worker.storage (args w n)) (entrySlots body.image.proc (entryArgs n (n+k) w)) :=
  aligned_as s body body.image.certificate.signature w

end ViveProofs.ABI.Tuple
