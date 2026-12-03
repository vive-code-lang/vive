-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.External.Source
import ViveProofs.Renderer.Shared.External.Wrapper
import ViveProofs.Renderer.Shared.Source
import ViveProofs.Renderer.Shared.Tuple
import ViveProofs.Renderer.Shared.Values
import ViveProofs.Renderer.Shared.Wrapper

/-! Stack allocation and direct pointer semantics for scalar C.
    `Shared.runs` compares every execution prefix to isolated
    frames. `Shared.export_eq` transports the complete public
    result to the direct store, including preflight and refusal.
    `Shared.External.executed` and `Shared.External.export_eq`
    include external replies, ordered copies from provider stages,
    and the final host state. -/
