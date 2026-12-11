-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Representation.Metrics
import ViveProofs.Diagnostics.Editor.Navigation.Admission

/-! Layout equations for procedures checked directly from a graph,
    a captured source inventory or a program loaded from the filesystem. -/
namespace ViveProofs.Surface.Layout.Representation
open Vive.Surface
open Order
open Effects.Link (Documents restored_documents)
open Diagnostics.Editor (Returned)
open Diagnostics.Editor.Navigation (documents of_graph)

theorem documented (docs : Documents graph) (admit : Frontend.admit graph provider opts = .ok front)
    (ordinary : front.operations = none) : Certified front.checked.types :=
  ⟨documented_ordered docs admit ordinary,documented_distinct docs admit ordinary,documented_resources docs admit ordinary⟩

theorem restored (load : ModuleGraph.restore c docs = .ok graph)
    (admit : Frontend.admit graph provider opts = .ok front) (ordinary : front.operations = none) :
    Certified front.checked.types := documented (restored_documents load) admit ordinary

theorem loaded (load : Returned (ModuleGraph.load path original tab standalone saved) u graph v)
    (admit : Frontend.admit graph provider opts = .ok front) (ordinary : front.operations = none) :
    Certified front.checked.types := documented (documents load) admit ordinary

theorem program (run : Returned (Program.loadWith path opts savedRead) start p stop) (ordinary : p.operations = none) :
    Certified p.checked.types := by
  obtain ⟨g,_,load,check⟩ := Returned.then_.mp run
  obtain ⟨provider,admit⟩ := of_graph check
  exact loaded load admit ordinary

end ViveProofs.Surface.Layout.Representation
