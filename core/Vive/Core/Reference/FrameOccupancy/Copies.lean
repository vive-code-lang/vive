-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Slices

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

variable {resources : Resources}

private def copyable (rs : List Record) (row : Facts) (buf : Nat) (src : Option Nat) : Bool :=
  match row[buf]! with
  | .data (.buffer t) =>
    disposable rs (Fact.store (layout rs t)) && src.all fun i => decide (row[i]!.fits (.slice t))
  | _ => false

def copyTarget : Op → Option (Nat × Option Nat)
  | .copyWithin buf .. | .extendWithin buf .. => some (buf,none)
  | .appendSlice buf src | .copyFromSlice buf _ _ src => some (buf,some src)
  | _ => none

def copies (rs : List Record) (row : Facts) (op : Op) : Option Edges := do
  let (buf,src) ← copyTarget op
  if copyable rs row buf src then some ⟨row,some row⟩ else none

private theorem extract (xs : Array Value) (items : ∀ v ∈ xs, Shaped rs k v) :
    ∀ v ∈ xs.extract lo hi, Shaped rs k v := by
  intro v hit
  obtain ⟨i,_,rfl⟩ := Array.mem_extract_iff_getElem.mp hit
  exact items _ (Array.getElem_mem _)

private theorem append (l : ∀ v ∈ (xs : Array Value), Shaped rs k v)
    (r : ∀ v ∈ (ys : Array Value), Shaped rs k v) : ∀ v ∈ xs ++ ys, Shaped rs k v := by
  intro v hit; exact (Array.mem_append.mp hit).elim (l v) (r v)

/-- Copying preserves the buffer's element representation. For
    disposable elements it also preserves resource accounting. -/
structure Copied [Resources] (rs : List Record) (args : Slots) (row : Facts) (s : Slots) (m : Memory) (out : Effect) (t : Ty) : Prop where
  frame : Matches rs args row out.slots
  conserve : (∀ (a : Asset) v, Shaped rs (layout rs t) v → a.value v = 0) → Ownership.Step s m out

theorem Copied.cost (h : Copied rs args row s m out t) (plain : disposable rs (Fact.store (layout rs t)))
    (_ : Asset.capacity.frame s ≤ m.held) : Ownership.Step s m out :=
  h.conserve (fun a _ item => omitted a (Fact.stored (args := args) item) plain)

private theorem written (seen : Matches rs args row s) (buf : row[d]! = .data (.buffer t))
    (old : s[d]! = some (.buffer cap xs))
    (items : ∀ x ∈ xs, Shaped rs (layout rs t) x) (newItems : ∀ x ∈ ys, Shaped rs (layout rs t) x) :
    Copied rs args row s m ⟨true,s.set! d (some (.buffer cap ys)),m⟩ t := by
  refine ⟨seen.update buf (.buffer newItems),fun plain => preserved fun asset => asset.replace ?_⟩
  have free (xs : Array Value) (each : ∀ x ∈ xs, Shaped rs (layout rs t) x) : weight asset.value xs.toList = 0 :=
    weight.zero _ (fun x hx => plain asset x (each _ (Array.mem_toList.mp hx)))
  simp [old,free _ items,free _ newItems]

theorem copies_effect (seen : Matches rs args a s) (raw : runOp policy s m op = .ok out)
    (copy : copyTarget op = some (d,src)) (kind : a[d]! = .data (.buffer t))
    (source : src.all fun i => decide (a[i]!.fits (.slice t))) : Copied rs args a s m out t := by
  cases op <;> cases copy
  all_goals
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
      apply written seen kind (source_slot held) items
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
    · cases more; exact ⟨seen,fun _ => unchanged _ _⟩


theorem copies_sound (seen : Matches rs args a s)
    (raw : runOp policy s m op = .ok out) (check : copies rs a op = some e) :
    Handled rs args s m out e := by
  obtain ⟨⟨buf,src⟩,copy,ok⟩ := Option.bind_eq_some.mp check
  change (if copyable rs a buf src then some ⟨a,some a⟩ else none) = some e at ok
  split at ok <;> cases ok
  rename_i valid
  unfold copyable at valid
  split at valid <;> try contradiction
  rename_i t kind
  obtain ⟨plain,condition⟩ := Bool.and_eq_true_iff.mp valid
  have transferred := copies_effect seen raw copy kind condition
  refine ⟨?_,transferred.cost plain⟩
  cases passed : out.ok <;> simp only [Edges.observed,passed,Bool.false_eq_true,↓reduceIte]
  · exact ⟨_,rfl,transferred.frame⟩
  · exact transferred.frame

end Vive.Core.Reference.FrameOccupancy.Composition
