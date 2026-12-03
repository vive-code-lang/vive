-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Native.Package
import ViveProofs.Protocols.Native.Children

/-!
# Cancellation in native workers (VC-009)

`selected` follows the public export from the selected graph to the
protected invocation in the emitted C. `packaged` follows the separate
host recipe. `emitted_child` identifies the right worker of each selected
join in the same translation unit. `both_entries` covers the two Rust
entry points when projection shapes are specialized.

The emitter renders the statement plans interpreted by `parent_spec`
and `child_spec`. `masked_prefix` covers an interruption at any boundary
and every partial execution. `restored_prior` and `after_publication`
identify the visits preceding restoration and possible delivery. A
refused acquisition skips the body and reaches the common restore.

The host implements the pthread state operations. Synchronous body
fragments preserve the disabled state, and their ordinary returns
continue to the next phase. Realizing these plans in machine code
depends on C compilation, the linked runtime and the host providers.
-/
