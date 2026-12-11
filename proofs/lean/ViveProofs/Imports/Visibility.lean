-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Header
import ViveProofs.Imports.Direct

namespace ViveProofs.Imports
open Vive.Source
open Vive.Source.Reachable
open Vive.Surface.Frame (CodeGroup)
open Std

private theorem guarded {paths : Paths} {o : Option (String × CodeGroup)} :
    (do
      let (file,group) ← o
      guard (paths.contains file)
      return group) = some g ↔ ∃ file, file ∈ paths ∧ o = some (file,g) := by
  cases o with
  | none => simp
  | some pair =>
    rcases pair with ⟨file,group⟩
    simp only [HashSet.mem_iff_contains]
    cases h : paths.contains file <;> simp [guard,h,and_assoc,and_comm,and_left_comm]
    change ¬ none = some g
    simp

theorem indirect_visible (cat : Catalog headers origins) :
    ((scope deps headers origins f calls).codes.indirect.bind (· name)) = some g ↔
      deps.getD f [] ≠ [] ∧ Visible deps headers f name g := by
  by_cases filled : !origins.isEmpty && !(deps.getD f []).isEmpty
  · have children : deps.getD f [] ≠ [] := by
      have yes := filled
      simp at yes
      exact yes.2
    simp only [scope,FrameInterface.importProviders,filled,↓reduceIte]
    change (do
      let (file,group) ← origins[name]?
      guard ((importsFor deps f).contains file)
      return group) = some g ↔ _
    simp only [imports_reachable,guarded]
    unfold Catalog at cat
    simp only [Visible,reachable_iff,cat,ne_eq,children,not_false_eq_true,true_and]
  · have empty : (scope deps headers origins f calls).codes.indirect = none := by
      simp only [scope,FrameInterface.importProviders,if_neg filled]
      exact indirect_inherited _ _ _
    rw [empty]
    constructor
    · intro bad; contradiction
    · rintro ⟨children,p,_,read⟩
      rw [← cat] at read
      have nonempty : origins.isEmpty = false := by
        cases h : origins.isEmpty with
        | false => rfl
        | true => rw [HashMap.getElem?_of_isEmpty h] at read; contradiction
      exact (filled (by simp [nonempty,children])).elim

private theorem leaf (path : Path deps root file) (none_ : deps.getD root [] = []) : file = root := by
  induction path with
  | here => rfl
  | edge _ link ih => rw [ih,none_] at link; contradiction

/-- The lazy family resolver agrees with the entire import closure.
    The catalog includes local and exported families with unique origins. -/
theorem visible_iff (cat : Catalog headers index) :
    Codes.group? (scope deps headers index file calls).codes name = some g ↔
      Visible deps headers file name g := by
  unfold Codes.group?
  cases read : (scope deps headers index file calls).codes.direct[name]? with
  | some candidate =>
    have local_ := scope_direct_visible read
    constructor
    · intro eq
      cases Option.some.inj eq
      exact local_
    · intro other
      rw [local_.unique cat other]
      rfl
  | none =>
    change ((scope deps headers index file calls).codes.indirect.bind (· name)) = some g ↔ _
    rw [indirect_visible cat]
    refine ⟨And.right,fun visible => ⟨?_,visible⟩⟩
    obtain ⟨p,path,found⟩ := visible
    intro noDeps
    rw [leaf path noDeps] at found
    rw [scope_direct,found] at read
    contradiction

/-- A reachable declared family resolves with exactly its authored tags. -/
theorem visible_tag (cat : Catalog headers index) (reaches : Path deps file origin)
    (exported : exports headers origin name = some g) (h : Codes.Group g raw) :
    Codes.lookup (scope deps headers index file calls).codes name key = some i ↔ Codes.Has raw key i := by
  have seen := (visible_iff (calls := calls) cat).mpr ⟨origin,reaches,exported⟩
  simp only [Codes.lookup,seen,Option.bind,h.index.get]
  constructor
  · exact fun entry => ⟨_,h.numbered,entry⟩
  · rintro ⟨_,numbered,entry⟩
    rw [h.numbered.unique numbered]
    exact entry

/-- A family from a sibling file outside this root's import closure is hidden. -/
theorem inaccessible (cat : Catalog headers index) (forbidden : ¬ Path deps file origin)
    (exported : exports headers origin name = some g) :
    Codes.group? (scope deps headers index file calls).codes name = none := by
  cases read : Codes.group? (scope deps headers index file calls).codes name with
  | none => rfl
  | some h =>
    obtain ⟨p,link,other⟩ := (visible_iff cat).mp read
    rw [←cat] at exported other
    have eq : p = origin := congrArg Prod.fst (Option.some.inj (other.symm.trans exported))
    exact (forbidden (eq ▸ link)).elim

end ViveProofs.Imports
