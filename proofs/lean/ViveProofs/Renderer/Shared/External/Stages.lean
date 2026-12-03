-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.External.Stages
import ViveProofs.Renderer.Shared.External.Grammar
import ViveProofs.Renderer.Shared.Fragments
import ViveProofs.Renderer.Hosted.Adapter

/-! The word left in a stage can be read precisely when the host
    supplied a value there. The stages are fresh and remain stable
    when the adapter writes through its formal pointers. -/
namespace ViveProofs.Renderer.Shared.External
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Copies Handler Reply)
open Vive.C.Scalar.Shared (Frame)
open Vive.C.Scalar.Shared.External
variable {f : Frame} {i j : Nat} {heap : Store} {h : Handler} {r : Reply} {ps : Copies}

abbrev Front (f : Frame) (heap : Store) := f.view (f.release heap)
abbrev Fits (f : Frame) (n : Nat) := ∀ i, i < n → f.slot i < f.limit

theorem fits (ptr : Loan parent site addr) : Fits (parent.nest site addr n) n := by
  intro i hi
  change _ < parent.limit + n
  cases h : Shared.borrowed site addr i with
  | none => rw [fresh_slot h]; omega
  | some _ => rw [borrowed_slot h]; have := ptr.live h; omega

theorem front (pos : f.slot i < f.limit) : Front f heap i = heap (f.slot i) := if_pos pos

theorem clear (bound : Bounded f.limit heap) : f.release (stages f h r heap) = heap := by
  funext i
  by_cases pos : i < f.limit
  · simp [Frame.release,stages,pos]
  · simp [Frame.release,pos,bound i (Nat.le_of_not_gt pos)]

theorem cell (slot : h.operands[j]? = some none) : stages f h r heap (f.limit+j) = some (word (r.get j)) := by
  have top : ¬ f.limit + j < f.limit := by omega
  have offset : f.limit + j - f.limit = j := by omega
  simp [stages,top,offset,slot]

theorem supplied (slot : h.operands[j]? = some none) : load f (stages f h r heap) j = r.get j := by
  have obj := cell (f := f) (heap := heap) (r := r) slot
  cases value : r.get j with
  | none => simp [load,Foreign.read,obj,value,word]
  | some w =>
    rw [value] at obj
    exact Hosted.read_value obj

theorem assigned_front (sep : Distinct f) (pos : f.slot i < f.limit) (v : Cell) :
    Front f (put heap (f.slot i) v) = put (Front f heap) i v := by
  have kept : f.release (put heap (f.slot i) v) = put (f.release heap) (f.slot i) v := by
    funext k
    by_cases eq : f.slot i = k
    · subst k; simp [Frame.release,put,pos]
    · simp [Frame.release,put,eq]
  unfold Front
  rw [kept,put_view sep]

def Ready (f : Frame) (heap : Store) (r : Reply) (p : Nat × Nat) :=
  f.slot p.1 < f.limit ∧ load f heap p.2 = r.get p.2

abbrev Routed (f : Frame) (heap : Store) (r : Reply) (ps : Copies) := ∀ p ∈ ps, Ready f heap r p

theorem prepared (shape : Shape h) (within : Fits f h.params.length) :
    Routed f (stages f h r heap) r (h.writes r.ok) := by
  intro p in_
  have dest := shape.destination r.ok p in_
  have pos : p.1 < h.params.length := by
    cases got : h.params[p.1]? with
    | none => simp [got] at dest
    | some _ => exact (List.getElem?_eq_some_iff.mp got).1
  exact ⟨within _ pos,supplied (shape.source _ p in_)⟩

theorem preserves (old : Routed f heap r ps) (dst : i < f.limit) (v : Cell) : Routed f (put heap i v) r ps := by
  intro p pos
  obtain ⟨inside,read⟩ := old p pos
  have apart : i ≠ f.limit + p.2 := by omega
  refine ⟨inside,?_⟩
  simpa [load,Foreign.read,put,apart] using read

end ViveProofs.Renderer.Shared.External
