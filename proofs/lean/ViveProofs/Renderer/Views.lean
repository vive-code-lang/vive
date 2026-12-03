-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Access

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
    scalar values and array-backed byte descriptors.

    [Public ABI](Views/ABI.lean) follows the parsed guards and
    worker through return. Source and C admit the same completed
    observations, accounting for publication into each word result
    object or into a returned structure. A refusal retains the
    worker's final byte heap and the caller's old word results.
    [Provider contracts](Views/Access.lean) identify the length,
    load, store and write-then-refuse effects of the supplied
    mutable-byte library for arbitrary admitted inputs. -/
