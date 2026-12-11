-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pipeline.Lower

/-! The physical layout of a source body carries exactly its
    selected symbol and visibility. A later row with the same
    source key can affect this pair only if its naming differs. -/

namespace ViveProofs.Surface.Emission

open Vive.Surface

abbrev Layouts := Std.HashMap String ProcedureLayout

def Physical (l : ProcedureLayout) (n : String) (private_ : Bool) := l.name = n ∧ l.isPrivate = private_

theorem initial_layout (types : TypeEnv) (f : CheckedFunction) (symbol : String) (private_ : Bool) :
    Physical (defaultLayout types f symbol private_) symbol private_ := by
  unfold defaultLayout
  split <;> exact ⟨rfl,rfl⟩

def Selected (m : Layouts) (key name : String) (private_ : Bool) :=
  ∃ l, m[key]? = some l ∧ Physical l name private_

private theorem select (types) (symbol : CheckedFunction → String) (visible : CheckedFunction → Bool)
    (xs : List CheckedFunction) (initial : Layouts)
    (same : ∀ g ∈ xs, g.decl.name.text = key → symbol g = name ∧ (!visible g) = private_)
    (issued : Selected initial key name private_ ∨ ∃ g ∈ xs, g.decl.name.text = key) :
    Selected (xs.foldl (fun m f => m.insert f.decl.name.text (defaultLayout types f (symbol f) (!visible f))) initial)
      key name private_ := by
  induction xs generalizing initial with
  | nil => simpa using issued
  | cons g xs ih =>
    apply ih _ (fun _ mem => same _ (.tail _ mem))
    by_cases h : g.decl.name.text = key
    · obtain ⟨nm,vis⟩ := same g (.head _) h
      left
      refine ⟨defaultLayout types g (symbol g) (!visible g),?_,?_⟩
      · simp [h]
      · simpa [nm,vis] using initial_layout types g (symbol g) (!visible g)
    · simpa [Selected,h,Std.HashMap.getElem?_insert] using issued

theorem layout (p : Pipeline) (symbol : CheckedFunction → String) (visible : CheckedFunction → Bool)
    (mem : f ∈ p.checked.functions) (same : ∀ g ∈ p.checked.functions, g.decl.name.text = f.decl.name.text →
      symbol g = symbol f ∧ visible g = visible f) :
    Selected (p.layouts symbol visible) f.decl.name.text (symbol f) (!visible f) := by
  unfold Pipeline.layouts
  rw [←Array.foldl_toList]
  apply select _ symbol visible _ _ _ (.inr ⟨f,Array.mem_toList.mpr mem,rfl⟩)
  intro g seen eq
  obtain ⟨nm,vis⟩ := same _ (Array.mem_toList.mp seen) eq
  exact ⟨nm,by rw [vis]⟩

end ViveProofs.Surface.Emission
