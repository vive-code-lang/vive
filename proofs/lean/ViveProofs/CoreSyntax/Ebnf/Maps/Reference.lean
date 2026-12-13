-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Reference
import ViveProofs.CoreSyntax.Ebnf.Maps.Linked

/-! Certify a concrete header or its worker in a linked program. -/
namespace ViveProofs.CoreSyntax.Ebnf.Reference
open Vive.Core (Result)

def mapRules (r : Reference md) : Maps.Rules r.rules := ⟨r.maps,r.bytes⟩

def readMap (r : Reference md) (ws : List String) : Result (PLift (Maps.Request r.rules ws)) :=
  if h : Physical.Maps.Start ws then .ok ⟨r.mapRules.request_iff.mp h⟩ else .error "expected a map header"

theorem map_iff (r : Reference md) : (r.readMap ws).isOk ↔ Maps.Request r.rules ws := by
  refine Iff.trans ?_ r.mapRules.request_iff
  unfold readMap
  split <;> simp_all [Except.isOk,Except.toBool]

def readMaps (r : Reference md) (ms : List Vive.Source.Module) :
    Result {ps : List Vive.Core.Proc // Maps.Program r.rules ms ps} :=
  match h : Vive.Frontend.declarations ms with
  | .ok out => .ok ⟨out.program.procs,r.mapRules.program h⟩
  | .error msg => .error msg

end ViveProofs.CoreSyntax.Ebnf.Reference
