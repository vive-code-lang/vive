-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Objects.Operations
import ViveProofs.Objects.Inspection

/-!
# VC-007 · Typed object storage

`Objects.inspect shape` constructs a law for the actual storage layout.
Scalar objects cover all admitted integer widths, signs and intervals,
booleans, and raw IEEE fields. A value read from a scalar stores exactly
its original bytes. Arrays inherit the element law for any length. Records
compose the field laws when their offsets are ordered, disjoint and within
the parent extent. `Objects.Law.copy` transfers a value obtained from a
successful read to any complete destination of the same shape.

`Objects.inspected` proves that every recursively aligned shape passes
this inspection. `Objects.lawful` exposes its law directly.

`Objects.Window.write_read` connects these laws to the production
Reference instructions. Given an externally backed window, a word-sized length and
an in-range index, a write of a loaded value succeeds, the next read
recovers that value, and all other element reads retain their original
outcome. The memory edit is confined to the borrowed window and preserves
region extents, allocator state and receipts. `Window.exchanged` gives the
exact permutation of all element reads after exchanging two loaded objects.
-/
