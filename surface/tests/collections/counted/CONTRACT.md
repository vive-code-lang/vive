# Count loops with collection owners

## Current clients

The [reader](reader.vive) acquires an [opaque vector](../typed/bag.vive),
calls a [fill policy](policy.vive) and drains what was pushed, even if
growth was denied. It releases the vector on return or refusal. The
[ascending policy](ascending.vive) also checks the item domain on each
iteration.

```sh
./vive run surface/tests/collections/counted/reader.vive observe 3 7 0 0
python3 -m unittest surface.tests.component.test_count_instances surface.tests.component.test_count_opaque_modules surface.tests.component.test_count_imported_helpers surface.tests.component.test_count_module_authority surface.tests.component.test_count_sequential_families
```

The first call returns `[0,21,7,3]`. The tests compare the original histories
with Reference and native allocations. They vary the policy’s module, the
loop bound and the caller’s aliases. Two implementations of the same layout
keep distinct owner identities.

## Historical R3 proposal

Private independent test design; Root owns implementation/publication/heavy work.
Read basis `83bd112a78a91c7ad97e36b3fcd63de7b18689e2`. All sources, expectations
and commands in this packet are **unrun**. No imports, queries, builds or shared
edits occurred. This is a composition gap, not a new vector/deque connector.

Admit the intersection of S-ITER-001/002 and existing S-LIBRARY-002: one standalone
private ordinary resource family, with every bodyless owner operation selecting
its complete explicit closed instance. Preserve the existing ordinary implicit
family and scalar-only explicit targets. Private Surface `edit` bodies remain
allowed; a body with an owner parameter is not a missing-target prototype.
Unused explicit finalizers must also pass the normal instance validator. No
procedure names, infallibility, physical owner word width or vector-specific
layout may substitute for checked type/role facts.

Keep closed-word argument validation, finalizer-derived owner type, source
nominal identity, scalar-name mapping and occupancy on both exits. Take consumes
before payload guards; edit retains the exact owner. Scalar arguments are
independent left-to-right snapshots: a Core push may consume its copied item
formal while the original Surface value remains usable. Restore vacant scalar
temporaries before payload guards. No grammar, ABI or type-default change follows.

Keep count capture/index immutability and exact owner tuples at conditions,
backedges/break/continue. A retained helper return retains its input; an owning
function may consume then return, preserving separate zero-trip duty. A Source
acquisition stays outside every active loop, including Count0, owner-free bodies,
transitive helpers and repeated while conditions. Existing owner-free top-level
preheader semantics are unchanged. Allocation/growth **inside an already checked
push provider** is not a fresh Source acquisition and must remain permitted.

Refuse mixed implicit/explicit owner prototypes, explicit-family failure markers,
imports/public owners, multiple families, pending/borrowed/host/projection mixes,
owning stored sums and explicit transitions. Retain current whole-graph checks,
including unused declarations/helpers; never erase unsupported nodes before
dispatch. S-LIBRARY-002 validation still decides wrong arguments, inaccessible
operations, key/order constraints, retained-error terminals and physical type
mismatches. Diagnostic priorities in cases.json are proposed, not measured;
Root must resolve any earlier preflight priority before implementing the gate.

## Frozen inputs and minimal candidate

candidate.vive is the exact existing
`surface/tests/collections/direct/candidate.surface.vive` with only the fill
while replaced by `for i in 0..count`, `seed+Item(i)`, and removal of pushed's
declaration/increment. Successful push's arm becomes empty; refused flag/break,
guard, drain, final close and Report stay unchanged. The candidate is currently
outside S-ITER-002 admission because its owner prototypes have CoreTargets.

cases.json references the complete original32 file by immutable Git/blob and
lists every case ID. Load every row and compare **all** fields unchanged:
allocation attempt/order/sizes, forced relocation, successful allocations,
releases/live blocks, values and traps. Do not turn it into a values-only view.
Original wrong-pop and lost-refused-prefix controls remain required.

Report is **four** output words: tag then Total/Item/Count (zero inactive words).
Inputs remain count/seed/capacity/guard. The existing observer's trap sentinels
are `[987654321,987654322,987654323,987654324]`. This is neither policy Report3
nor Result2. Source release's declared Err branch remains in the program; these
actual vector fixtures do not establish an exercised release-refusal path.

The seven small accepted additions independently cover zero/positive body trap,
endpoint capture under body mutation, post-push scalar snapshots on success and
refusal, a retained fill helper and same-name scalar shadow. Explicit-source
refusal neighbors isolate constructor-in-zero-loop/transitive helper, continuing
consumption, index assignment, scalar-shadow owner misuse, mixed prototypes,
nonterminal finalizer, missing type argument and marker-family exclusion. The
mixed-family neighbor uses actual nongeneric Reader procedures, with a fully
explicit positive counterpart, so missing vector names/type arguments cannot
masquerade as rejection. Preserve existing retained/consuming-helper custody
rules; this composition adds no blanket ban on existing helper forms.

## Deliberate historical migration

Preserve `representations/cases.json` intended_R1 fields and all old receipts.
Use the separate proposed R3 map for X1 ordinary Reader explicit finalizer,
X3 buffer<word> finalizer and X4 opaque Deque<word> finalizer: all become checked
with their matching actual providers and API-equal while controls. X2 remains
checked. These unused-finalizer witnesses must not be hardcoded away. X4 is an
admission migration, not a new deque runtime campaign; no deque rewrite is needed.
Update affected component/source inventory assertions deliberately, retaining
the old immutable R1 contract and using the existing R2 migration style.

## Next gates, after Root freezes/reviews

Review both specs and compatibility mappings; amend S-ITER-002's blanket explicit
CoreTarget exclusion only for this family, preserving S-LIBRARY-002. Companion
Core remains an ordinary checked instance/call boundary; no backend theorem is
added. Check candidate + old direct while + migration controls through normal
Source/check/API/context and both emitters with actual complete provider snapshots.
Do not use synthetic nominal metadata for the physical buffer/opaque providers.

Reuse `core/std/owned_vector.vive`, the complete vector32 literals and physical
allocator/Reference observers under `surface/tests/collections/vector/`, and
existing direct-instance wrong-code controls. New counted products need fresh
Core admission/snapshots, Report4 typed C exports and O0/O2/fatal sanitizer checks;
the old direct replay uses Python asserts and old setup, so prefer current guarded
record/process/retirement utilities with explicit checks rather than rerunning it
as a purported new bounded receiver. Save first attempts and exact source/tool/
provider pins; retire owned outputs after consumers exit. No execution is supplied
by this packet. Direct/opaque collection qualifications and old cost losses stay
historical. No cost, infallibility, native refinement or whole-agent claim follows.
Later authored commits require `type(scope): imperative summary`.
