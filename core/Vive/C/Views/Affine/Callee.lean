-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Kernel

/-! Resolve an element call against the actual scalar definitions
    and read its caller parameter routes. -/
namespace Vive.C.Views.Affine
open Mapping (Target Kernel Port Timed)

structure Child (find : Program.Resolver) (w : Worker) (site : Call.Site) where
  kernel : Port find site.symbol
  routes : List Call.Route
  binds : site.routes w.vars kernel.callee.worker.params = some routes
  ready : site.preflight = none
  flat : ∀ r ∈ routes, r.window = none

def child? (find : Program.Resolver) (w : Worker) (site : Call.Site) : Option (Child find w site) := do
  let k ← Kernel.resolve find site.symbol
  let keys := site.routes w.vars k.callee.worker.params
  if valid : keys.isSome ∧ site.preflight = none then
    let routes := keys.get valid.1
    if only : ∀ r ∈ routes, r.window = none then
      return ⟨k,routes,(Option.some_get _).symm,valid.2,only⟩
  none

def Child.target (c : Child find w site) : Target := ⟨c.kernel.callee,c.routes,c.kernel.plain,c.flat⟩

def Child.run (c : Child find w site) (s : Slots) (heap : Heap) : Timed Frame :=
  match c.target.load w.vars s with
  | none => .invalid
  | some args =>
    let response := c.kernel.code.apply c.target.worker.vars args
    ⟨response.steps+1,response.result.map fun (ok,ret) => ⟨site.toInvocation.exit ok,c.target.restore s ret,heap⟩⟩

end Vive.C.Views.Affine
