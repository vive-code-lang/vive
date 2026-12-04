-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Estimate
import ViveProofs.Renderer.Views.Mapping.Capture

/-! Initialize the interval estimate with the input field width
    and any captured-word bound in the emitted preheader. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
open Core.SSA.WordFacts (Matches Known)
open C.Views.Mapping.Facts (high)
variable {p : Plan} {x y : UInt64} {cap : Option UInt64}

private theorem captured (bound : bounded p (some y)) : Matches (C.Views.Mapping.Facts.captured p) y := by
  unfold C.Views.Mapping.Facts.captured
  cases h : p.guard_.bound
  · exact Core.SSA.WordFacts.unknown y
  · rename_i entry
    obtain ⟨_,v⟩ := entry
    exact Core.SSA.WordFacts.within UInt64.zero_le (by simpa [bounded,h] using bound)

private theorem agree (left : Matches a x) (right : ∀ y, cap = some y → Matches b y) :
    Facts.Agrees (C.Views.Mapping.Facts.initial a (cap.map fun _ => b))
      (C.Views.initial w (arguments x cap) #[]).slots := by
  intro i k read
  by_cases first : i=0
  · subst i
    simp [C.Views.Mapping.Facts.initial] at read
    cases read
    refine ⟨x,?_,left⟩
    cases cap <;> simp [C.Views.initial,arguments,readWord,inherit,Value.inherit,Array.getElem?_append]
  cases cap with
  | none =>
    simp [C.Views.Mapping.Facts.initial,List.lookup,beq_eq_false_iff_ne.mpr first] at read
  | some y =>
    by_cases hit : i=1
    · subst i
      simp [C.Views.Mapping.Facts.initial] at read
      cases read
      refine ⟨y,?_,right y rfl⟩
      simp [C.Views.initial,arguments,readWord,inherit,Value.inherit,Array.getElem?_append]
    · simp [C.Views.Mapping.Facts.initial,List.lookup,beq_eq_false_iff_ne.mpr first,beq_eq_false_iff_ne.mpr hit] at read

private theorem limits (fit : x ≤ p.source.maxValue) (have_ : Access p cap) (bound : bounded p cap) :
    Facts.Agrees (C.Views.Mapping.Facts.inputs p) (C.Views.initial w (arguments x cap) #[]).slots := by
  have same : p.binding.captured.map (fun _ => C.Views.Mapping.Facts.captured p) = cap.map (fun _ => C.Views.Mapping.Facts.captured p) := by
    cases h : p.binding.captured <;> cases cap <;> simp [Access,h] at have_ ⊢
  unfold C.Views.Mapping.Facts.inputs
  rw [same]
  intro i k
  exact agree (Core.SSA.WordFacts.within UInt64.zero_le fit) (fun y e => captured (e ▸ bound))

theorem ceiling (method : Method find w p) (fit : x ≤ p.source.maxValue) (shape : Access p cap) (bound : bounded p cap)
    (done : (method.apply x cap).result = some v) : v.value ≤ high method := by
  obtain ⟨⟨ok,out⟩,r,eq⟩ := Option.map_eq_some'.mp done
  rw [←eq]
  obtain ⟨val,first_⟩ := first r
  unfold high
  simp only [exchange,returned,first_,Option.getD_some]
  split
  · exact (Facts.estimate_ok (limits fit shape bound) r first_).upper
  · exact fit

private theorem below {limit : Option UInt64} (le : x ≤ y) (fit : fits limit y) : fits limit x := by
  cases limit with
  | none => rfl
  | some v => exact decide_eq_true (UInt64.le_trans le (of_decide_eq_true fit))

theorem equivalent (c : Check find w p) (fit : x ≤ p.source.maxValue) (shape : Access p cap) (bound : bounded p cap)
    (done : (c.method.apply x cap).result = some v) : fits p.binding.maximum v.value = fits c.route.limit.bound v.value := by
  rcases c.matched with equal | ⟨raw,expanded⟩
  · rw [equal]
  · have small := ceiling c.method fit shape bound done
    rw [below small raw,below small expanded]

end ViveProofs.Renderer.Views.Mapping
