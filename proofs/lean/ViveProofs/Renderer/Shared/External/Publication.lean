-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.External.Sequence

/-! Every selected assignment has its own destination. The ordered
    stores consequently agree with the provider model's final map,
    including undefined publication from an uninitialized stage. -/
namespace ViveProofs.Renderer.Shared.External
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Handler Reply Copies)
open Vive.C.Scalar.Shared (Frame)
open Vive.C.Scalar.Shared.External
variable {f : Frame} {heap : Store} {h : Handler} {r : Reply} {ps : Copies} {i j : Nat}

private abbrev Live (r : Reply) (heap : Store) (ps : Copies) :=
  ∀ p ∈ ps, writable heap p.1 ∧ (r.get p.2).isSome

private def recorded (r : Reply) (heap : Store) (ps : Copies) : Store :=
  fun k => match ps.lookup k with
    | none => heap k
    | some j => (r.get j).map fun x => word (some x)

private theorem different (apart : i ∉ ps.map Prod.fst) (pos : p ∈ ps) : i ≠ p.1 :=
  fun eq => apart (eq ▸ List.mem_map.mpr ⟨p,pos,rfl⟩)

private theorem live_put (apart : i ∉ ps.map Prod.fst) : Live r (put heap i v) ps ↔ Live r heap ps := by
  constructor <;> intro ok p pos <;> simpa [writable,put,different apart pos] using ok p pos

private theorem live_cons : Live r heap ((i,j)::ps) ↔ (writable heap i ∧ (r.get j).isSome) ∧ Live r heap ps :=
  List.forall_mem_cons

private theorem next (apart : i ∉ ps.map Prod.fst) (read : r.get j = some x) :
    recorded r (put heap i (word (some x))) ps = recorded r heap ((i,j)::ps) := by
  have old : ps.lookup i = none := List.lookup_eq_none_iff.mpr (fun _ pos => bne_iff_ne.mpr (different apart pos))
  funext k
  by_cases eq : i = k
  · subst k
    simp [recorded,old,read,put]
  · have no : (k == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
    simp [recorded,List.lookup_cons,eq,no,put]

private theorem final (apart : (ps.map Prod.fst).Nodup) :
    replay r heap ps = if Live r heap ps then some (recorded r heap ps) else none := by
  induction ps generalizing heap with
  | nil => simp [Live,replay,scatter]; rfl
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨fresh,more⟩ := List.nodup_cons.mp apart
    simp only [replay,scatter,assign,id_eq,live_cons]
    by_cases yes : writable heap i
    · rw [if_pos yes]
      cases val : r.get j with
      | none => simp [yes]
      | some x =>
        have done := ih (heap := put heap i (word (some x))) more
        rw [next fresh val] at done
        by_cases ok : Live r heap ps
        · have ok' := (live_put (v := word (some x)) fresh).mpr ok
          rw [if_pos ok'] at done
          rw [if_pos ⟨⟨yes,rfl⟩,ok⟩]
          simpa [yes] using done
        · have ok' := mt (live_put (v := word (some x)) fresh).mp ok
          rw [if_neg ok'] at done
          rw [if_neg (fun h => ok h.2)]
          simpa [yes] using done
    · simp [yes]

theorem released (shape : Shape h) (within : Fits f h.params.length) (valid : Valid f heap) :
    (publish f h r heap).map f.view = h.finish (f.view heap) r := by
  rw [ordered shape within valid,final (shape.distinct r.ok)]
  rfl

end ViveProofs.Renderer.Shared.External
