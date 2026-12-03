-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.External.Stages

/-! Run the assignment list under the physical addressing scheme.
    Its projection is an ordered list of writes to formal positions
    using exactly the stages supplied in the reply. -/
namespace ViveProofs.Renderer.Shared.External
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Handler Reply Copies)
open Vive.C.Scalar.Shared (Frame)
open Vive.C.Scalar.Shared.External
variable {f : Frame} {heap out : Store} {h : Handler} {r : Reply} {ps : Copies}

abbrev replay (r : Reply) := scatter id (fun _ => r.get)

private theorem available (pos : f.slot i < f.limit) : writable (Front f heap) i = writable heap (f.slot i) := by
  simp only [writable,front pos]

theorem sequence (sep : Distinct f) (ready : Routed f heap r ps) :
    (scatter f.slot (load f) heap ps).map (Front f) = replay r (Front f heap) ps := by
  induction ps generalizing heap with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨⟨inside,read⟩,next⟩ := List.forall_mem_cons.mp ready
    simp only [replay,scatter,assign,id_eq,available inside,read]
    cases writable heap (f.slot i)
    · rfl
    cases r.get j with
    | none => rfl
    | some v =>
      have done := ih (preserves next inside (word (some v)))
      rw [assigned_front sep inside] at done
      exact done

private theorem untouched (ran : scatter f.slot src heap ps = some out) : Protects f heap out := by
  induction ps generalizing heap with
  | nil => cases ran; intro _ _; rfl
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨next,put_,more⟩ := Option.bind_eq_some.mp ran
    unfold assign at put_
    split at put_ <;> try contradiction
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some'.mp put_
    intro k off
    rw [ih more k off,put,if_neg (off _)]

theorem ordered (shape : Shape h) (within : Fits f h.params.length) (valid : Valid f heap) :
    (publish f h r heap).map f.view = replay r (f.view heap) (h.writes r.ok) := by
  rw [publish,Option.map_map]
  change (scatter f.slot (load f) _ _).map (Front f) = _
  rw [sequence valid.distinct (prepared shape within)]
  simp only [Front,clear valid.bounded]

theorem keeps (valid : Valid f heap) (run : publish f h r heap = some out) : Protects f heap out := by
  obtain ⟨next,writes,rfl⟩ := Option.map_eq_some'.mp run
  intro i off
  have same := untouched writes i off
  by_cases pos : i < f.limit
  · simpa [Frame.release,stages,pos] using same
  · simp [Frame.release,pos,valid.bounded i (Nat.le_of_not_gt pos)]

end ViveProofs.Renderer.Shared.External
