-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Shapes
import ViveProofs.Effects.Api.Edits.Header
import ViveProofs.Surface.Rewrite.Arrays

/-! The ordered function definitions and the set of native
    record layouts depend only on the selected headers. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

open ViveProofs.Surface.Rewrite (Paired Ordered)

def Row (a b : TypeEnv) (x y : String × CheckedFunction) := x.1 = y.1 ∧ Header a b x.2 y.2

abbrev Procedures (i j : Interface) := Paired (Row i.checked.types j.checked.types)

theorem Header.surface {i j : Interface} (h : Header i.checked.types j.checked.types f g) (s : Shapes i.checked.types j.checked.types) :
    Driver.sourceOnly i f = Driver.sourceOnly j g := by
  unfold Driver.sourceOnly Driver.ValueEntry.sourceOnly Driver.ValueEntry.ofFunction
  dsimp only
  rw [s.owners,h.params,h.result]

theorem Header.native {i j : Interface} (h : Header i.checked.types j.checked.types f g) (s : Shapes i.checked.types j.checked.types) :
    Driver.nativeRecord i f = Driver.nativeRecord j g := by
  unfold Driver.nativeRecord Driver.hasRecordBoundary
  rw [h.surface s,h.params,h.result,s.contains]

theorem Header.flat (h : Header a b f g) (s : Shapes a b) : Driver.flatLayout a f = Driver.flatLayout b g := by
  unfold Driver.flatLayout
  rw [s.width,h.params,h.result]

private theorem visit {r : α → β → Prop} {xs : Array α} {ys : Array β}
    {act : α → σ → Id (ForInStep σ)} {act' : β → σ → Id (ForInStep σ)} (h : Paired r xs ys)
    (same : ∀ x y, r x y → ∀ s, act x s = act' y s) (s : σ) : forIn xs s act = forIn ys s act' := by
  have aux : ∀ (xs : List α) (ys : List β), Ordered r xs ys → ∀ s, forIn xs s act = forIn ys s act' := by
    intro xs
    induction xs with
    | nil => rintro (_|⟨y,ys⟩) h s; rfl; simp [Ordered] at h
    | cons x xs ih =>
      rintro (_|⟨y,ys⟩) h s
      · simp [Ordered] at h
      obtain ⟨head,tail⟩ := Ordered.cons.mp h
      rw [List.forIn_cons,List.forIn_cons,same x y head]
      cases act' y s with
      | done z => rfl
      | yield z => exact ih _ tail z
  rw [←Array.forIn_toList,←Array.forIn_toList]
  exact aux _ _ h.lists s

private abbrev State := MProd (Array (String × Lean.Json)) (Std.HashSet String)

theorem Procedures.definitions (h : Procedures i j xs ys) (s : Shapes i.checked.types j.checked.types) :
    i.definitions xs = j.definitions ys := by
  unfold Interface.definitions
  dsimp only
  apply congrArg (fun st : State => (st.1,st.2))
  apply visit h
  rintro ⟨n,f⟩ ⟨_,g⟩ ⟨rfl,hdr⟩ st
  dsimp only at hdr ⊢
  rw [hdr.native s,hdr.surface s,hdr.signature,hdr.labels,hdr.flat s,s.select,s.records,hdr.params,hdr.result]

end ViveProofs.Effects.Api.Edits
