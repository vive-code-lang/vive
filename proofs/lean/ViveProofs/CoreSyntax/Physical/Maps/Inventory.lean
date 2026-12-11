-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Grid
import ViveProofs.CoreSyntax.Linked.Source
import ViveProofs.CoreSyntax.Linked.Rows
import ViveProofs.CoreSyntax.Resolved.Header

/-! Layout set definitions in the frontend vocabulary have the
    original source order, unique set names and unique tags. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (Line LayoutSet problemAt)
open Types (Each each_iff)
open Linked (RowKind)

def Collected (lines : List Line) (sets : List LayoutSet) :=
  Each (fun ln s => DeclaredSet ln.words s) lines sets ∧ (sets.map LayoutSet.name).Nodup

def Inventory (ms : List Vive.Source.Module) := Collected (ms.flatMap RowKind.layout.lines)

theorem Collected.proper (h : Collected ls sets) : Domains sets :=
  fun _ m => let ⟨_,_,src⟩ := h.1.right m; src.proper

private theorem collect {ls : List Line}
    (sources : (ls.mapM fun ln => problemAt ln.location (LayoutSet.parse ln.words)) = .ok sets)
    (unique : Vive.Identifier.distinct "layout set" (sets.map LayoutSet.name) = .ok ()) :
    Collected ls sets :=
  ⟨((each_iff _).mp sources).imp (fun _ _ _ r => set_iff.mp (Linked.problem_iff.mp r)),Vive.Identifier.distinct_iff.mp unique⟩

theorem vocabulary (run : Vive.Frontend.vocabulary files = .ok scope) :
    Collected (files.flatMap RowKind.layout.stored) scope.sets := by
  unfold Vive.Frontend.vocabulary at run
  repeat' obtain ⟨_,_,run⟩ := Vive.Core.Result.bind_ok run
  cases run
  apply collect <;> assumption

theorem plan (h : Linked.Plan ms files scope out) : Inventory ms scope.sets := by
  unfold Inventory
  rw [← RowKind.layout.inventories h.sources]
  exact vocabulary h.types

end ViveProofs.CoreSyntax.Physical.Maps
