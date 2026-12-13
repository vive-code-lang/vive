-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transition.Objects
import Vive.Core.TypeBindings
import Vive.Core.Reference.FrameOccupancy.Dense
import Vive.Core.Reference.FrameOccupancy.Projection

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

variable {resources : Resources}

private def backing : Value → Array Value
  | .record xs => xs.toArray
  | .buffer _ xs | .slice xs .. => xs
  | .compact _ c => c.pending.toArray
  | _ => #[]

private theorem backed (shape : Shaped rs k v) (uniform : elements t k) (hit : x ∈ backing v) :
    Shaped rs (layout rs t) x := by
  cases shape <;> try contradiction
  case product ts vs width items =>
    have member : x ∈ vs := by simpa [backing] using hit
    obtain ⟨i,vi,eq⟩ := List.mem_iff_getElem.mp member
    have ti : i < ts.length := by omega
    have same : ts[i] = t := beq_iff_eq.mp (List.all_eq_true.mp uniform _ (List.getElem_mem ti))
    exact Shaped.field (.product width items) ((getElem?_pos ts i ti).trans (congrArg some same))
      ((getElem?_pos vs i vi).trans (congrArg some eq))
  case slice items _ | buffer items => cases beq_iff_eq.mp uniform; exact items _ hit
  case cell item => cases beq_iff_eq.mp uniform; simp [backing] at hit; cases hit; exact item
  case indexed => simp [backing] at hit
  case cursor items =>
    cases beq_iff_eq.mp uniform
    apply items
    exact List.mem_append_right _ (by simpa [backing] using hit)

private theorem whole_sound (shape : Shaped rs k v) (items : elements t k)
    (ok : StorageRead.window.accepts indirect k) :
    Shaped rs (.slice t) (if indirect then .reference v else v).whole := by
  have data := fun x hit => backed (x := x) shape items hit
  cases shape <;> try contradiction
  all_goals cases indirect <;> try contradiction
  all_goals exact .slice data (by first | assumption | simp)

theorem whole_type (ok : t.sliceElement? = some e) : wholeSource rs e (layout rs t) := by
  cases t <;> try contradiction
  case' ref t => cases t <;> try contradiction
  all_goals cases Option.some.inj ok; simp [wholeSource,layout,StorageRead.accepts,elements]

theorem Shaped.whole_resident (shape : Shaped rs k v) (src : wholeSource rs e k) :
    Shaped rs (.slice e) v.whole := by
  unfold wholeSource at src
  split at src
  · cases shape with
    | reference val => exact whole_sound val (Bool.and_eq_true_iff.mp src).2 (Bool.and_eq_true_iff.mp src).1
  · exact whole_sound shape (Bool.and_eq_true_iff.mp src).2 (Bool.and_eq_true_iff.mp src).1

theorem Shaped.unchanged (shape : Shaped rs k v) (window : k = .bytes ∨ k = .span) : v.whole = v := by
  rcases window with rfl|rfl <;> cases shape <;> rfl

theorem Matches.backed (seen : Matches rs args a slots) (valid : Composition.residentOf rs a[i]! t)
    (read : liveAt slots i = .ok v) : ∀ x ∈ backing v.referent, Shaped rs (layout rs t) x := by
  unfold Composition.residentOf at valid
  cases kind : a[i]!.kind <;> simp only [kind,Option.any_none,Option.any_some] at valid
  · contradiction
  have shape := seen.value (.inr kind) read
  intro x hit
  cases shape <;> try contradiction
  case reference item => exact Composition.backed item valid hit
  all_goals apply Composition.backed _ valid hit; constructor <;> assumption

theorem base_array (xs : Array Value) (lo hi : Nat) :
    (xs.toSubarray lo hi).array = xs := by
  unfold Array.toSubarray; split <;> split <;> rfl

theorem selected_array (project : Span.project src i n = some v) : v.array = src.array := by
  unfold Span.project at project
  split at project <;> cases project
  rfl

theorem slices_sound (seen : Matches rs args a s)
    (raw : runOp policy s m op = .ok out) (check : slices rs a typed op = some e) :
    Handled rs args s m out e := by
  cases op <;> try contradiction
  case openSpan d _ _ _ =>
    simp only [slices] at check
    split at check <;> cases check
    rename_i clean
    obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> cases done
    · exact ⟨seen.put d (Fact.stored .span),fun _ => preserved fun a =>
        a.replace (by simp [omitted a (seen.slot d) clean])⟩
    · exact .no seen
  case openSlice dst src _ _ =>
    simp only [slices] at check
    split at check <;> try contradiction
    rename_i t kind
    split at check <;> cases check
    rename_i valid
    obtain ⟨v,held,next⟩ := Result.bind_ok raw
    have data := seen.backed valid.2 held
    dsimp only at next
    split at next <;> try contradiction
    all_goals
      simp only [pure_bind] at next
      obtain ⟨_,_,next⟩ := Result.bind_ok next
      obtain ⟨_,_,done⟩ := Result.bind_ok next
      split at done
      · rename_i view project
        cases done
        have cells : ∀ v ∈ view.array, Shaped rs (layout rs t) v := by
          rw [selected_array project,base_array]
          exact data
        have source := source_slot held
        have projected := Projection.slice (xs := view.array) (lo := view.start) (hi := view.stop) source raw rfl (by
          simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,within seen valid.1])
        exact ⟨seen.put dst (Fact.project (source ▸ seen.slot src) projected
          (.slice cells ⟨view.start_le_stop,view.stop_le_array_size⟩)),fun _ => preserved fun a =>
            a.replace (by simp [omitted a (seen.slot dst) valid.1])⟩
      · cases done; exact .no seen

end Vive.Core.Reference.FrameOccupancy.Composition
