-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Artifact

/-! # Byte views in emitted C

    `certify` reads the preflight of a public function, including direct
    and cached range guards. [Helper linkage](Views/Preflight.lean)
    identifies the exact mathematical address and overlap conditions.

    `inspect` additionally follows the actual call to its mixed word
    and byte worker. The supported body has scalar arithmetic, branches,
    length reads and fully guarded u8 loads and stores. A typed image
    matches every Reference fuel budget and returns its exact heap and
    every live slot. The pointer model shares allocation objects across
    views, so overlapping reads observe prior stores. An empty view can
    carry a null pointer. [Worker proof](Views/Typed.lean)

    `Artifact.source_to_c` and `Artifact.c_to_source` transfer a
    completed invocation in either direction between the original
    graph and the parsed C worker. The optimizer can change its
    instruction count. Inputs relate the logical frame to the actual
    scalar values and array-backed byte descriptors. -/
