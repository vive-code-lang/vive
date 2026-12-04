-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Guarantees
import ViveProofs.Surface.Frontend

/-!
# Service reports of the interpreted source and its issued artifact

The service runner consumes the selected, linked worker graph. Its
ordinary and explicit observation routes share the input parser.
The source interpretation and the graph prepared for the emitted
service produce the same text or diagnostic under every option.
-/
namespace ViveProofs.Optimization.Service
open Vive.Core
open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Service (Product product Same compare run)
variable {p : Checked} {trusted : List String} {opts : Optimizer.Options}

/-- The source interpretation has the same complete response as the
graph used by the two public routes. -/
structure Interpreted (s : Surface.Selected p src catalog "main") (trusted : List String) (opts : Optimizer.Options) where
  built : Product p trusted opts
  interpreted : Same s.whole.meaning built.graph

def fromSource (s : Surface.Selected p src catalog "main") (trusted : List String := []) (options : Optimizer.Options := {}) :
    Result (Interpreted s trusted options) := do
  let c ← product p trusted options
  return ⟨c,(← compare s.whole.meaning c.graph).down⟩

theorem Interpreted.lowered {s : Surface.Selected p src catalog "main"} (cert : Interpreted s trusted opts) :
    Same s.whole.meaning cert.built.workers.lowering.graph := cert.built.interpreted cert.interpreted

theorem Interpreted.reference {s : Surface.Selected p src catalog "main"} (cert : Interpreted s trusted opts)
    (selected : Vive.Compiler.Service.flags? p args = some flags) :
    Vive.Compiler.reference p args = (RunOptions.parse {} flags >>= fun cfg => run s.whole.meaning cfg) :=
  cert.built.source_reference cert.interpreted selected

/-- A retained source report reaches the complete parsed C model
through the linked graph selected by the public compiler. -/
theorem Interpreted.worker {s : Surface.Selected p src catalog "main"} (cert : Interpreted s trusted opts)
    {α : Type} {e : Vive.Compiler.Service.Worker.Engine α}
    (native : Vive.Compiler.Service.Worker.Certificate cert.built e)
    (ran : run s.whole.meaning cfg = .ok text) (env : native.body.environment = false ∨ environment = true) :
    ∃ report, Vive.C.Service.Report.decode text = .ok report ∧
      ∀ n ≥ Vive.Compiler.Service.Worker.fuel, native.execute environment cfg n = .ok (Vive.C.Service.Response.ordinary true report) :=
  native.reported ((cert.interpreted cfg).symm.trans ran) env

/-- The emitted service publishes the source report on every schedule
covered by its native order certificate, at every budget from the
first observed completion onward. -/
theorem Interpreted.schedules {s : Surface.Selected p src catalog "main"} (cert : Interpreted s trusted opts)
    (native : Vive.Compiler.Service.Worker.Orders cert.built) (chosen : native.Offered ticks)
    (ran : run s.whole.meaning cfg = .ok text) (env : native.image.body.environment = false ∨ environment = true) :
    ∃ report k, Vive.C.Service.Report.decode text = .ok report ∧
      ∀ n ≥ k, native.execute ticks environment cfg n = .ok (Vive.C.Service.Response.ordinary true report) :=
  native.reported chosen ((cert.interpreted cfg).symm.trans ran) env

open Vive.Compiler.Service.Worker.Targets (Family)

/-- For either granularity and every target configuration, any order
allowed by the reported scheduling scope reproduces the source result. -/
theorem Interpreted.targets {s : Surface.Selected p src catalog "main"} (cert : Interpreted s trusted opts)
    (all : Family cert.built) (target : Vive.C.Service.Profile) (kind : Vive.C.Service.Body.Scheduling.Granularity)
    (permitted : (Family.strength all kind).allowed ticks) (ran : run s.whole.meaning cfg = .ok text)
    (env : (Family.proof all target kind).image.body.environment = false ∨ environment = true) :
    let v := Family.proof all target kind
    ∃ report k, Vive.C.Service.Report.decode text = .ok report ∧
      ∀ n ≥ k, v.execute ticks environment cfg n = .ok (Vive.C.Service.Response.ordinary target.observe report) :=
  (Family.proof all target kind).reported (Family.offers all target kind permitted) ((cert.interpreted cfg).symm.trans ran) env

end ViveProofs.Optimization.Service
