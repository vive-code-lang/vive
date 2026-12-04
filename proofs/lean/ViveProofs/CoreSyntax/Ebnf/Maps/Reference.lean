-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Reference
import ViveProofs.CoreSyntax.Ebnf.Maps.Linked

/-! Each reader returns a complete derivation under the linked
    grammar. The map reader certifies its symbolic source before
    the frontend resolves imported layout names and mapper types. -/
namespace ViveProofs.CoreSyntax.Ebnf.Reference
open Vive.Core (Result LayoutSet)

def mapRules (r : Reference md) : Maps.Rules r.rules := ⟨r.maps,r.bytes⟩

def readMap (r : Reference md) (ws : List String) : Result (PLift (Maps.Request r.rules ws)) :=
  if h : Physical.Maps.Start ws then .ok ⟨r.mapRules.request_iff.mp h⟩ else .error "expected a map header"

theorem map_iff (r : Reference md) : (r.readMap ws).isOk ↔ Maps.Request r.rules ws := by
  refine Iff.trans ?_ r.mapRules.request_iff
  unfold readMap
  split <;> simp_all [Except.isOk,Except.toBool]

def readLayouts (r : Reference md) (ws : List String) : Result {s : LayoutSet // Maps.Layouts r.rules ws s} :=
  match h : LayoutSet.parse ws with
  | .ok s => .ok ⟨s,r.mapRules.layouts_iff.mp h⟩
  | .error msg => .error msg

def readMaps (r : Reference md) (ms : List Vive.Source.Module) :
    Result {ps : List Vive.Core.Proc // ∃ sets, Maps.Program r.rules ms sets ps} :=
  match h : Vive.Frontend.declarations ms with
  | .ok out => .ok ⟨out.program.procs,r.mapRules.program h⟩
  | .error msg => .error msg

end ViveProofs.CoreSyntax.Ebnf.Reference
