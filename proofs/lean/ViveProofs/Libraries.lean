-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.SearchWindow
import ViveProofs.Libraries.IndexedSort
import ViveProofs.Libraries.StructuralKeys
import ViveProofs.Libraries.Bytes
import ViveProofs.Libraries.WordMap
import ViveProofs.Libraries.WordVector
import ViveProofs.Libraries.WordDeque
import ViveProofs.Libraries.WordSet
import ViveProofs.Libraries.UTF8
import ViveProofs.Libraries.Endian
import ViveProofs.Libraries.WordSpan
import ViveProofs.Libraries.Order

/-!
# Functional specifications of authored libraries

With a `Supplied.Snapshot` of the library and its Core provider,
`WordVector.certifyModule`, `WordMap.certifyModule`, `Bytes.certifyModule`
and `Search.certifyModule` produce a `Libraries.Complete` certificate. `Complete.exact` identifies
every public function in the parsed source. `checked` supplies its
operation-specific proof for the actual selected graph. For collection
bindings, `Forwarding` derives one caller per declaration. The client
retains the entire original source capture and its provider.
`Supplied.prepare` reuses one admission across all selections.

For S-LIBRARY-023–028/031/039 and VC-007, `WordVector.certifyModule`
checks all 25 public operations. Each has an exact result, scalar
snapshots, owner state, allocation history and instruction bound.
The precondition for an incoming owner is a list of word values with
length ≤ capacity < 2^64. Search returns the first matching index.
Insertion and removal preserve order, and swap-removal moves the
last word into the gap. Split returns the suffix in a second owner,
append moves words while retaining the empty donor, and resize
shortens the prefix or fills the extension from its scalar argument.
The dedup certificate connects the selected scan and compacting
pass to `List.eraseReps`. See `checks/WordVector.lean`.

For S-LIBRARY-032 and S-LIBRARY-035, `Libraries.WordMap.certify`
checks lookup, membership, length, usable capacity, emptiness and
release. `WordMap.Table.get` scans the occupied key/value pairs. The
selected hash probe calculates the same lookup on a valid backing
with unique reachable keys and spare capacity. `WordMap.certifyInit`
selects the minimum suitable power of two and accounts for allocation.
`WordMap.certifyClear` (S-LIBRARY-037) removes all pairs, preserving
the backing width and the entire memory state. Both establish the
representation invariant for an empty map. For S-LIBRARY-036,
`WordMap.certifySize` proves that reservation and shrinking preserve
every stored pair, with the exact tagged result and allocation effects.
The selected rehash transfers residents to a new backing of minimum
sufficient width. `WordMap.certifyWrite` (S-LIBRARY-032/034) proves
exact pair insertion and in-place replacement. A duplicate insert
keeps the stored value. A refused request retains the original table.
`WordMap.certifyRemove` (S-LIBRARY-033/043) follows the backshift
loop, proving that every remaining key is reachable even in wrapped
clusters. The two pair-returning forms publish the same ordered words.
Their transport proofs distinguish a direct query from a loan of a
fresh snapshot and verify that both temporary slots are released.
`WordMap.certifyIteration` covers all seven owning iterator and
drain operations, including recovery of an empty map, intact refusal
on a nonempty drain and complete disposal of the remaining pairs. See `checks/WordMap.lean`
for the complete module replay.

For S-LIBRARY-042, `ViveProofs.Libraries.Bytes.certifyFill` and
`certifyReverse` inspect the actual selected byte editing loops. They
prove the exact content of every byte in the result, the returned length
and preservation of all other bytes and storage. An out-of-range fill
value refuses during preflight. Reversing twice restores the original
memory, including the backing of a shifted view. `Bytes.certifyRead`
checks equality and lexicographic comparison against the first different
byte or, for equal prefixes, the shorter length.

For S-LIBRARY-044, `Vive.Core.Reference.Library.Search.Side.position`
specifies each insertion index by a linear scan. `Search.member_iff` describes
the half-open interval containing all equal words in a sorted span.
`Search.kernel?` checks the actual allocated binary search loop.
`Search.Kernel.executes` proves its result and a logarithmic instruction bound.

`ViveProofs.Libraries.Search.certify` takes a captured Surface client
and its supplied Core library. It checks the public type, variant order,
payloads and the selected call chain. `Certificate.search` proves the
result and termination for both the expanded source and the linked
Reference runner. `Search.certifyWindow` covers clients that select a
half-open child span, including guard-only refusal on invalid endpoints.
See `checks/Libraries.lean` for the four public queries and the imported
policy's windowed search.
-/
