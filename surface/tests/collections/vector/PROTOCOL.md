# A bounded vector through Surface

Freeze this independent workload before writing its Surface client, Core adapter
or replay. This is an integration and complete-cost experiment, not a proposed
new keyword, generic type implementation or public-owner capability.

Use Core's existing `std/owned_vector.vive` library, including the vector implementation
published through `210fbd9e`. A small ordinary checked Core module wraps a
`Vector<word>` in a nongeneric opaque resource. Its public procedures acquire,
push, pop and release. Surface keeps explicit numeric bounds, ordinary refusal
policy and its selected terminal handler. Count the complete adapter and relevant
library/provider dependencies in both authoring treatments. A Core client may
use the same adapter or the stronger direct library route; qualify both before
selecting the denominator. Generated Core is not an authoring control.

## Behavior

Inputs are `count:0..17`, `seed:0..63`, `capacity:0..17` and a Bool `guard`.
Every input validates before allocation. Acquire a vector with the requested
capacity. Push `seed + i` for i from zero to count-1, with checked Item=0..63
arithmetic. On allocation refusal, stop pushing and preserve the accepted prefix.
After the fill phase, guard=true checks seed against Small=0..3; a failure traps
even if an earlier push returned an ordinary refusal. Arithmetic traps stop
immediately. Modeled traps release the vector once, retaining no live storage.

Drain by popping until empty. Record the sum, first popped item (zero when empty)
and number drained. Their domains are Total=0..1071, Item=0..63 and Count=0..17.
Release explicitly, then return a declaration-order tag and three payload words:

| Tag | Meaning | Payloads |
| --- | --- | --- |
| 0 | Complete | Sum, first pop, drained count |
| 1 | Acquisition refused | Zero, zero, zero |
| 2 | A push refused; accepted prefix drained | Sum, first pop, drained count |
| 3 | Release refused | Sum, first pop, drained count |

The real release adapter consumes the vector and always succeeds. Its explicit
Surface error alternative must remain represented but is unreachable under this
library contract. Do not claim it was exercised by successful real-library runs.
An empty pop is an ordinary zero-code refusal, not a trap. Tag 1 and tag 2 also
carry legitimate zero-code failures without encoding absence in a payload.

The fixed cases include nonempty and zero-capacity allocation, several growth
steps, forced allocation refusal before and during growth, checked arithmetic,
late traps and invalid public inputs. Allocation denial is zero-based and only
counts actual positive-size allocation attempts. Pin the current growth policy:
empty storage grows to four words, then doubles; explicit initial capacity stays
as requested. Native instrumentation must force successful growth to move,
retain the old allocation on refusal, record requested byte sizes and prove no
live blocks remain. Every successful backing allocation must be freed once.
The reference uses its separate allocation policy; never implement expected
program output inside the adapter or allocator.

## Qualification and controls

Use independent literal cases in cases.json. Emit both call strategies, require
actual Core admission and Reference execution, and run native O0/O2/ASan+UBSan
with Clang and GCC. Observe all result pointers on trap, allocation attempts,
requested sizes, live blocks and frees. Missing tools and sanitizer diagnostics
fail the run. Record committed source, Core tool build, exact library source and
all failures; no clean pass may be inferred from an interrupted report.

The checker must reject abandoning the opaque resource, use after release and
releasing twice. Admitted adapter controls must include a wrong pop value and a
push-refusal path that clears the retained prefix while returning an owner.
The latter is legal custody but wrong behavior: both Reference and the physical
native observer must detect lost values under forced allocation refusal. Keep
custody, preservation of contents and external allocation effects distinct.

This first experiment includes no borrowed element, nested owner, user generic,
concurrent vector, foreign driver, arbitrary native fault or cancellation promise.
Do not turn a successful monomorphic adapter into a broad collection guarantee.
Source, agent cost, binary size and runtime comparisons are separate measurements;
count setup and glue before claiming progress toward or beyond the 2x floor.

The initial freeze named `std/vector.vive`, which is the separate System-frame
word collection. Source inspection corrects that path to the typed-storage
`std/owned_vector.vive` before qualification. No literal behavior, allocation
expectation or domain changes with this module-selection correction.
