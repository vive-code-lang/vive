-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Standard
import ViveProofs.Libraries.Authored
import ViveProofs.Libraries.SearchWindow
import ViveProofs.Libraries.IndexedSort
import ViveProofs.Libraries.StructuralKeys
import ViveProofs.Libraries.Resident
import ViveProofs.Libraries.BTree
import ViveProofs.Libraries.Slices

/-!
# Functional specifications of authored libraries

`Standard.load` captures the `.vive` files in `surface/std` and their
documented Core providers. `Standard.certify` returns a certificate for
every public function in the parsed modules. Run the full inventory from
`proofs/lean` with `lake env lean --error=hasSorry checks/Standard.lean`.
`Standard.Certificate.declared` identifies the parsed declarations by
module and name. `functionCount` proves their total is 118. For instance,
`(c.checked .hashset (.write true)).insert` gives the insertion theorem
for the word set retained in capture `c`.

Each `Complete` certificate retains its source, the generated forwarding
client and the evidence for the selected instruction graph. The type of
each operation’s certificate includes its public declaration and concrete
worker. `ResultAt` states the postcondition for the expanded source and
the serial Reference runner, with a sufficient instruction budget and
unchanged host state. For owned collections it includes the resulting
owner, memory and allocation history. The methods quantify over inputs
meeting their representation invariant and the specified allocator policy.

| Surface modules | Functions | Public proof and interpretation |
| --- | ---: | --- |
| `std.be`, `std.le` | 2 each | `Endian.Certificate` interprets fields of 1–8 bytes as base-256 integers and proves read/write round trips in both directions. |
| `std.bytes` | 4 | `Bytes.EditCertificate.edits` determines the entire memory after filling or reversing a window. `ReadCertificate` gives equality and unsigned lexicographic order. An invalid fill byte refuses before any access. |
| `std.deque` | 38 | `WordDeque.certifyModule` relates a sparse ring to its logical sequence through reads, edits, rotations, contiguous conversion, growth, iterators and drains. The `iter` and `range` clients observe the produced loan’s length within its scope. |
| `std.hashmap` | 23 | `WordMap.certifyModule` checks lookup against unique resident pairs, including wrapped clusters, backshift deletion, rehash, insertion, replacement and consuming iteration. |
| `std.hashset` | 10 | `WordSet.certifyModule` relates bucket chains and the free list to distinct resident words. Removal, reuse, reservation and both growth paths preserve the representation. Denied growth retains the owner. |
| `std.order` | 5 | `Order.Certificate.ordered` compares values in the requested nominal integer interval. The full inventory instantiates the unsigned word domain. `Order.certifyModule` takes a range for other instances. |
| `std.search` | 4 | `Search.Certificate.search` gives both insertion boundaries and the exact half-open interval of matches in a sorted unsigned span. `Search.certifyWindow` also covers invalid endpoints and empty shifted windows. |
| `std.utf8` | 2 | `UTF8.Certificate` connects the packed and scalar paths to canonical Unicode encodings. `failure` gives the longest complete prefix and the first invalid or truncated encoding. |
| `std.vector` | 25 | `WordVector.certifyModule` covers observations, edits and storage transfer over the ordered list of live words. Deduplication implements `List.eraseReps`. |
| `std.words` | 3 | `WordSpan.Certificate` specifies checked sum, multiplicity and the first matching index in an unsorted span. |

The individual module files expose `inspect` functions for a retained
selection and `certify` functions taking a source snapshot and root.
`Supplied.prepare` shares admission across several selections from one
capture. For a module with independent bodies, its own `certifyModule`
also checks the direct definitions. The budget in `librarySemantics` is
measured in Reference instructions.

For authored Core procedures, see `Libraries/Authored.lean`. That
inventory records each public signature and its checked instances,
including the exact Core exit frames and any registered functional rule.
-/
