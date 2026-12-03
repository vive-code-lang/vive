-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Capture

/-! # Structural keys

`StructuralKeys.certify files root` checks the key workers in the actual
specialization of the selected source. `Certificate.requests` lists its
retained operations and types. `Certificate.worker` gives their unique
declared traversal and its `Meaning`. `Covered.invoked` links a visited
source key expansion to the checked call.

For inputs of the Reference shape, `Declared.ready` needs word-sized
lengths for the owners the traversal will read. Each worker terminates,
restores its operands and preserves memory. The plan observes scalar
numbers, owned word sequences and nominal fields. Projected ordering
selects marked fields in declaration order. `Witness.compare_equal` ties
the comparison tag to structural equality and the sequence of words
fed into the hash. `Witness.hash_agreement` compares owned and borrowed
operations even across separately selected roots. -/
