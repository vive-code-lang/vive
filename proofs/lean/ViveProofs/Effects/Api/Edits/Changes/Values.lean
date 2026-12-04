-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Changes.Names

/-! Reconstruct the type catalogue from the location-free
    declarations. Its calculation reads the framed marker
    and declared result and ignores ordinary statements. -/
namespace ViveProofs.Effects.Api.Edits.Changes
open Vive.Surface
open Link
open ViveProofs.Surface.Rewrite (Paired)

def signature (g : ModuleGraph) (u : UnitSource) (a : Head) :=
  if Directory.qualified g then Directory.retype (Directory.reshape (Directory.localType g u a.binders)) a.signature else a.signature

def frame (g : ModuleGraph) (u : UnitSource) (a : Head) :=
  if a.isFrame then Directory.frameName (signature g u a) else none

private theorem material (g u d) : Directory.word g u d = (callable d).bind (frame g u) := by
  unfold Directory.word Directory.requirement callable
  cases d.value <;> rfl

theorem Edit.signature (e : Edit g h) (m : UnitChange u v) : Changes.signature g u = Changes.signature h v := by
  unfold Changes.signature
  rw [e.mode,e.inside m]

theorem Edit.frame (e : Edit g h) (m : UnitChange u v) (x : Headings a b) :
    Directory.word g u a = Directory.word h v b := by
  rw [material,material,x.callable_]
  unfold Changes.frame
  rw [e.signature m]

theorem Edit.value (e : Edit g h) (m : UnitChange u v) (x : Headings a b) :
    Directory.stored g u a = Directory.stored h v b := by
  unfold Directory.stored Directory.relabel Directory.memberType Directory.payload Directory.leaf
  rw [e.mode,x.value,e.canonical,m.name,e.address m,e.nominal m]

theorem Edit.values (e : Edit g h) (m : UnitChange u v) : Directory.values g u = Directory.values h v := by
  unfold Directory.values
  have types := Directory.filters m.decls (fun _ _ x => (e.value m x).symm)
  have frames := Directory.filters m.decls (fun _ _ x => (e.frame m x).symm)
  rw [types,frames]

theorem Edit.types (e : Edit g h) : Directory.catalogue g = Directory.catalogue h := by
  unfold Directory.catalogue
  rw [←Array.toList_map,←Array.toList_map]
  exact congrArg Array.toList (e.units.map_eq (fun _ _ x => e.values x))

end ViveProofs.Effects.Api.Edits.Changes
