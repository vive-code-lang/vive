-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Control.Execution
import ViveProofs.Renderer.Control.Worker

/-! Physical C labels and their checked projection to worker labels.
    `Control.read` covers an isolated worker. `invoke` maps the full
    call stack, and `linked_iff` preserves all runs with a relational
    external service. `public_` and `export_iff` give the public
    observation for closed and stateful calls respectively. -/
