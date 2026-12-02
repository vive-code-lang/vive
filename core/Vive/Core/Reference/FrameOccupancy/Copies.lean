-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Slices

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

private def copyable (rs : List Record) (row : Facts) (buf : Nat) (src : Option Nat) : Bool :=
  match row[buf]! with
  | .data (.buffer t) =>
    disposable rs (Fact.store (layout rs t)) && src.all fun i => decide (row[i]!.fits (.slice t))
  | _ => false

def copies (rs : List Record) (row : Facts) : Op → Option Edges
  | .copyWithin buf .. | .extendWithin buf .. => if copyable rs row buf none then some ⟨row,some row⟩ else none
  | .appendSlice buf src | .copyFromSlice buf _ _ src =>
    if copyable rs row buf (some src) then some ⟨row,some row⟩ else none
  | _ => none

private theorem extract (xs : Array Value) (items : ∀ v ∈ xs, Shaped rs k v) :
    ∀ v ∈ xs.extract lo hi, Shaped rs k v := by
  intro v hit
  obtain ⟨i,_,rfl⟩ := Array.mem_extract_iff_getElem.mp hit
  exact items _ (Array.getElem_mem _)

private theorem append (l : ∀ v ∈ (xs : Array Value), Shaped rs k v)
    (r : ∀ v ∈ (ys : Array Value), Shaped rs k v) : ∀ v ∈ xs ++ ys, Shaped rs k v := by
  intro v hit; exact (Array.mem_append.mp hit).elim (l v) (r v)

private theorem written (seen : Matches rs args row s) (buf : row[d]! = .data (.buffer t))
    (plain : disposable rs (Fact.store (layout rs t))) (old : s[d]! = some (.buffer cap xs))
    (items : ∀ x ∈ xs, Shaped rs (layout rs t) x) (newItems : ∀ x ∈ ys, Shaped rs (layout rs t) x) :
    Handled rs args s m ⟨true,s.set! d (some (.buffer cap ys)),m⟩ ⟨row,some row⟩ := by
  refine ⟨seen.update buf (.buffer newItems),fun _ => preserved fun asset => asset.replace ?_⟩
  have free (xs : Array Value) (each : ∀ x ∈ xs, Shaped rs (layout rs t) x) : weight asset.value xs.toList = 0 :=
    weight.zero _ (fun x hx => omitted asset (Fact.stored (args := args) (each _ (Array.mem_toList.mp hx))) plain)
  simp [old,free _ items,free _ newItems]

theorem copies_sound (seen : Matches rs args a s)
    (raw : runOp policy s m op = .ok out) (check : copies rs a op = some e) :
    Handled rs args s m out e := by
  cases op <;> try contradiction
  all_goals
    simp only [copies] at check
    split at check <;> cases check
    rename_i ok
    simp only [copyable] at ok
    split at ok <;> try contradiction
    rename_i t kind
    obtain ⟨plain,source⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨⟨cap,xs⟩,read,more⟩ := Result.bind_ok raw
    obtain ⟨_,held,done⟩ := Result.bind_ok read
    cases seen.value (shape := .buffer t) (.inr (by rw [kind];rfl)) held
    rename_i items
    cases done
    repeat' obtain ⟨_,read,more⟩ := Result.bind_ok more
    try dsimp only at more
    split at more
    · rename_i updated applied
      cases more
      apply written seen kind plain (source_slot held) items
      first
      | unfold IndexedBuffer.copyWithin at applied
      | unfold IndexedBuffer.extendWithin at applied
      | unfold IndexedBuffer.copyFromSlice at applied
      | unfold IndexedBuffer.appendSlice at applied
      split at applied <;> cases applied
      repeat' first | apply append | exact items | exact extract xs items
      all_goals
        obtain ⟨_,sliceRead,src⟩ := Result.bind_ok read
        cases seen.value (of_decide_eq_true source) sliceRead with
        | @slice ys _ lo hi each _ =>
          cases src
          unfold IndexedBuffer.materialize
          apply extract
          have same : (ys.toSubarray lo hi).array = ys := by unfold Array.toSubarray; split <;> split <;> rfl
          rwa [same]
    · cases more; exact .no seen

end Vive.Core.Reference.FrameOccupancy.Composition
