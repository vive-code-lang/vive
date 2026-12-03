-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Resolution

/-! Each output unit of declaration collection has the corresponding
    input unit's path, module name, and exactly one resolved declaration
    per input position. -/
namespace ViveProofs.Effects.Link
open Vive.Surface Vive.Surface.Resolve
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface.Rewrite (Ordered Paired)

private theorem folded {α β γ δ : Type} {act : β → α → Except String β} {xs : Array α} {init out : β}
    (view : β → δ × List γ) (rel : α → γ → Prop) (run : xs.foldlM act init = .ok out)
    (one : ∀ x a b, act a x = .ok b → ∃ y, rel x y ∧ view b = ((view a).1,(view a).2 ++ [y])) :
    ∃ ys, Ordered rel xs.toList ys ∧ view out = ((view init).1,(view init).2 ++ ys) := by
  rw [←Array.foldlM_toList] at run
  generalize xs.toList = inputs at *
  induction inputs generalizing init with
  | nil => cases run; exact ⟨[],by simp [Ordered],by simp⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,rest⟩ := bind_ok run
    obtain ⟨y,pair,more⟩ := one _ _ _ step
    obtain ⟨ys,pairs,after⟩ := ih rest
    exact ⟨y::ys,Ordered.cons.mpr ⟨pair,pairs⟩,by simp [after,more]⟩

private def view (s : Collected × Array Decl) := (s.1.linked.units,s.2.toList)

private theorem name_step {g : ModuleGraph}
    (ok : collectDeclaration (Names.collect g) ((Names.collect g).modules.get! u.parsed.name.text) u prev d = .ok next) :
    ∃ r, Symbols.rename g u d = .ok r ∧ view next = ((view prev).1,(view prev).2 ++ [r]) := by
  unfold collectDeclaration at ok
  dsimp only at ok
  split at ok <;> rename_i qual
  all_goals
    obtain ⟨r,act,ok⟩ := bind_ok ok
    refine ⟨r,by simpa only [Symbols.rename,qual,↓reduceIte] using act,?_⟩
    split at ok <;> cases ok
  all_goals simp [view,(collectNames_preserves _ _).1]

structure UnitPair (g : ModuleGraph) (u : UnitSource) (m : String × ParsedModule) : Prop where
  path : m.1 = u.label
  name : m.2.name = u.parsed.name
  declarations : Paired (fun d r => Symbols.rename g u d = .ok r) u.parsed.declarations m.2.declarations

private theorem unit_step {g : ModuleGraph} (ok : collectUnit (Names.collect g) prev u = .ok next) :
    ∃ m, UnitPair g u m ∧ next.linked.units.toList = prev.linked.units.toList ++ [m] := by
  unfold collectUnit at ok
  obtain ⟨⟨state,ds⟩,each,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  obtain ⟨_,pair,eq⟩ := folded view (fun d r => Symbols.rename g u d = .ok r) each (fun _ _ _ => name_step)
  obtain ⟨old,same⟩ := Prod.mk.inj eq
  change state.linked.units = prev.linked.units at old
  change ds.toList = _ at same
  simp only [view,Array.toList_empty,List.nil_append] at same
  rw [←same] at pair
  exact ⟨(u.label,{u.parsed with declarations := ds}),⟨rfl,rfl,by simpa using pair.arrays⟩,by simp [old]⟩

theorem Collect.ordered (ok : Collect g pre) : Paired (UnitPair g) g.modules pre.linked.units := by
  obtain ⟨_,pairs,eq⟩ := folded (fun c => ((),c.linked.units.toList)) (UnitPair g) ok (by
    intro _ _ _ read
    obtain ⟨m,one,step⟩ := unit_step read
    exact ⟨m,one,congrArg (fun xs => ((),xs)) step⟩)
  have out := congrArg Prod.snd eq
  change pre.linked.units.toList = _ at out
  simp only [Array.toList_empty,List.nil_append] at out
  rw [←out] at pairs
  simpa using pairs.arrays

theorem Collect.source (ok : Collect g pre) (unit : m ∈ pre.linked.units) (mem : r ∈ m.2.declarations) :
    ∃ u ∈ g.modules, ∃ d ∈ u.parsed.declarations, m.1 = u.label ∧ m.2.name = u.parsed.name ∧
      Symbols.rename g u d = .ok r := by
  obtain ⟨u,hit,pair⟩ := ok.ordered.mem_right unit
  obtain ⟨d,seen,renamed⟩ := pair.declarations.mem_right mem
  exact ⟨u,hit,d,seen,pair.path,pair.name,renamed⟩

end ViveProofs.Effects.Link
