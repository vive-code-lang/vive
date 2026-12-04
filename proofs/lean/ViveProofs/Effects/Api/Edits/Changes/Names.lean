-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Changes.Headers

/-! Matching module and declaration names give the same
    interpretation of local and qualified references across
    graphs, including builtins and lexical type parameters. -/
namespace ViveProofs.Effects.Api.Edits.Changes
open Vive.Surface
open Link
open ViveProofs.Surface.Rewrite (Paired)

private theorem exists_ {r : α → β → Prop} {f : α → Bool} {g : β → Bool} (h : Paired r xs ys)
    (eq : ∀ a b, r a b → f a = g b) : xs.any f = ys.any g := by
  rw [Bool.eq_iff_iff,Array.any_eq_true',Array.any_eq_true']
  exact (h.adapt (fun x y _ r => Bool.eq_iff_iff.mp (eq x y r))).exists_iff

theorem Edit.mode (e : Edit g h) : Directory.qualified g = Directory.qualified h := by
  unfold Directory.qualified
  have exposed := exists_ e.units (fun _ _ u => exists_ u.decls (fun _ _ d => d.exported))
  rw [exposed,e.units.1]

theorem Edit.canonical (e : Edit g h) : Directory.canonical g = Directory.canonical h := by
  unfold Directory.canonical
  rw [e.root,e.mode]

private def table (pairs : List (String × String)) := pairs.foldl (fun m p => m.insert p.1 p.2) ({} : Std.HashMap String String)

private theorem alias_table (u : UnitSource) : Directory.aliases u = table (aliases u) := by
  unfold aliases Directory.aliases table
  rw [List.foldl_map,Array.foldl_toList]

theorem UnitChange.aliases (m : UnitChange u v) : Directory.aliases u = Directory.aliases v := by rw [alias_table,alias_table,m.imports]

theorem UnitChange.names (m : UnitChange u v) : Directory.declares u = Directory.declares v := by
  funext n
  unfold Directory.declares
  apply exists_ m.decls
  intro a b eq
  have keep := congrArg (fun xs : Array String => xs.any (· == n)) eq.members
  simpa only [Array.any_map,Function.comp_def] using keep

theorem UnitChange.locate (m : UnitChange u v) : Directory.locate u = Directory.locate v := by
  unfold Directory.locate
  rw [m.name,m.names,m.aliases]

theorem Edit.address (e : Edit g h) (m : UnitChange u v) : Directory.address g u = Directory.address h v := by
  unfold Directory.address
  rw [e.canonical,m.locate]

theorem Edit.nominal (e : Edit g h) (m : UnitChange u v) : Directory.nominal g u = Directory.nominal h v := by
  unfold Directory.nominal
  rw [m.names,e.address m]

theorem Edit.inside (e : Edit g h) (m : UnitChange u v) : Directory.localType g u = Directory.localType h v := by
  unfold Directory.localType
  rw [e.nominal m]

end ViveProofs.Effects.Api.Edits.Changes
