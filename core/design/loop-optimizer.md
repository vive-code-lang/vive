# Core loop optimizer

Core plans loops after specializing calls in a checked procedure. The same helper can have different entry bounds in two exports, so inspect the **root that your caller uses** and select the helper with `--proc`. The [native loop report](../bench/optimizer/README.md) shows which schedules the compiler considered, which it chose, and what must hold at runtime. For the earlier passes that produced the graph, use the [optimizer workflow](../tools/optimizer.md).

## Inspect a worker that can refuse halfway through a record

With the [Core tools built](../README.md#try-it), run both commands from `core/`. They ask the planner to optimize the same C export for speed and size.

```sh
lake exe vive loops tests/integration/typed_lanes/maps.vive scatter --proc scatter --target c --json
lake exe vive loops tests/integration/typed_lanes/maps.vive scatter --proc scatter --target c --goal size --json
```

In [`scatter`](../tests/integration/typed_lanes/maps.vive), iteration `i` reads one byte from `src` and passes the eight-byte window starting at `dst[8*i]` to `put_record`. The helper writes a big-endian 16-bit field at offset 4. If the value equals `reject`, it returns an error immediately. Otherwise it writes the byte at offset 1. That order determines exactly which bytes a caller sees on failure.

Read `profiles[].plan.offers` for the requested worker.

| Report field | Interpretation for `scatter` |
| --- | --- |
| `kind` and `disposition` | With the default policy, speed selects `lanes`. The `ordered` candidate covers the same loop and reports `overlap`. Size reports `cost` for both and keeps the scalar loop. |
| `laneOutput.fields` | The writes appear in execution order as `(4, u16be)` and `(1, u8)`. |
| `laneOutput.offset`, `width` and `scale` | The first touched byte is 1 and the last is 5, so the writes span five bytes including the gap. Successive records start eight bytes apart. |
| `guards` | The call needs all eight bytes of each window, including byte 7. The grouped path tests that the windows fit and that every lane can commit. If a test fails, scalar execution resumes at the original loop header for the uncommitted group. |

Two [regression inputs](../tests/integration/typed_lanes/map_windows.py) show why the write order and window size both matter. For source bytes `1..33` and `reject = 19`, records 1–18 complete. Record 19 contains `00 13` at offsets 4–5 and still has its original byte at offset 1. With a 167-byte destination and no matching marker, 20 records fit. The last seven bytes could hold both fields, but the call refuses before writing either field because the window is short.

## From a checked graph to a schedule

If an expected schedule is missing, find the first stage that lacks the fact you need. Each [worker schedule](../Vive/Core/Optimize/Loops/Schedule.lean) retains the original loops in `plan.regions` and proposed replacements in `plan.offers`. A selected offer can still take a scalar path on a particular input.

| Question | Where to look |
| --- | --- |
| Did Core recognize the loop? | [Discovery](../Vive/Core/Optimize/Loops/Info.lean) builds a forest using dominance and checked edges. Inspect the header, latches, children, entry and exit arguments, and `irreducible`. Refusal and call preflight can introduce additional exits. |
| What can vary between iterations? | [Recurrence analysis](../Vive/Core/Optimize/Loops/Facts.lean) records the initial value, stride and trip test in the [region summary](../Vive/Core/Optimize/Loops/Summary.lean). [Entry spans](../Vive/Core/Optimize/Loops/EntrySpan.lean) combine guards on original paths with extent and difference facts. [Call summaries](../Vive/Core/Optimize/Loops/AccessSummary.lean) project a callee's accesses into the caller. |
| Was there a candidate? | [Planning](../Vive/Core/Optimize/Loops/Plan.lean) constructs [typed recipes](../Vive/Core/Optimize/Loops/Implementation.lean) for the checked worker. Match `entry` and `members` to the original instruction positions. Read the specific `recipe` and `guards`. |
| Why did another candidate win? | [Selection](../Vive/Core/Optimize/Loops/Select.lean) compares nonoverlapping regions. An outer loop competes with the combined score of disjoint inner loops. `unavailable` means the worker cannot use the offer, `cost` means its score fails the goal, `budget` means its own growth exceeds the budget, and `overlap` labels an eligible offer left out of the final selection. The [cost model](../Vive/Core/Optimize/Loops/Offers.lean) estimates setup, savings and growth. |
| What does the caller execute? | [Worker planning](../Vive/Core/Optimize/Workers.lean) passes the same [selected frames](../Vive/Core/Optimize/Workers/Frame.lean) to inspection and C emission. Rust bindings call these workers. Check the continuation for a failed entry guard, a partial group or a refused operation. The [checked interpreter](../README.md) executes the admitted graph for comparison. |
| When do lane writes become visible? | Follow [batch selection](../Vive/Core/Native/LaneSchedule.lean) into the [group driver](../Vive/Core/Native/LoopLanes/Group.lean). For a staged group, [output emission](../Vive/Core/Native/LoopLanes/Output.lean) fills a temporary per lap. The driver publishes those fields and register results only after validation. |

A helper can assume a minimum view length only when its
[incoming extent certificate](../Vive/Core/Optimize/Loops/Incoming/Certificate.lean)
accounts for every call to that helper in the selected export. For a window, the
minimum applies to the passed count. The length of the parent alone
cannot justify the helper's read. In the other direction, a callee can
establish that an index fits a view on one exit. The
[return bounds certificate](../Vive/Core/Optimize/ReturnBounds/Certificate.lean)
tracks that relation through later instructions in the caller.

A promise must hold at every return of the same kind. With only carried
promises, [inference](../Vive/Core/Optimize/ReturnBounds.lean) can take the
candidate view and index pairs from the first return of each kind. It
checks every proposed width at all returns of that kind.

Without a promise from a call or byte search, inference tries two fixed
frames. One has empty views. In the other, argument indices
equal the view extent. A path to a return of each kind under these frames
[rules out a positive local bound](../Vive/Core/Optimize/ReturnBoundsProof.lean),
so the compiler stops before pairing view arguments with words and
searching for gaps. The paths need to satisfy only the
[abstract arithmetic premises](../Vive/Core/Difference/CertificateProof.lean).
An actual execution may take different branches.

[Natural loop discovery](../Vive/ControlFlow/Loops.lean) scans edges
that point backward in reverse postorder. A target that dominates the
source is a loop header. Subtree sizes give each dominator a contiguous
interval, so one containment test decides whether an edge is a backedge.

Each natural loop and its children occupy a contiguous interval of
instruction ranks, even if the source places a body before its header.
Discovery counts a nested loop’s blocks when it contracts the loop into
its parent. The first block of that subtree in source order reserves the
whole interval. All regions share one array mapping instructions to ranks.
To list candidate sites in source order, discovery uses each instruction’s
innermost loop and includes sites in any remaining irreducible cycle.
It can collect those sites without expanding the members of every outer loop.
[Discovery](../Vive/Core/Optimize/Loops/Info.lean) records SSA arguments
on entries, backedges and exits. An edge between blocks of the same
innermost loop needs this record only when it reaches the header.
[Loop facts](../Vive/Core/Optimize/Loops/Facts.lean) use that interval
to find memory accesses and comparisons already resolved in the worker.
The [binary search](../Vive/Analysis/PartitionPoint.lean) finds the first
rank at or beyond each endpoint. Reports still show original instruction
numbers.

To recover the step of a counter, the planner follows the SSA inputs
needed for its expression on an [explicit stack](../Vive/Core/Optimize/Loops/Query.lean).
A dependency on an unfinished value stays unknown. At a join, all
admitted inputs have to yield the same expression. The same rule applies
when expressing a starting offset in terms of the loop limit, using only
edges entering from outside the loop.

The planner uses the same walk to find arithmetic bounds, read strides,
paired loads and internal worker arguments. An unknown operand can still
leave useful information. For example, a word selection can have two
equal choices even when its comparison is unknown. The walk also schedules
invariant computations before their uses, even when a jump reaches a
definition later in the file.

For a contiguous read-only reduction, the [planner](../Vive/Core/Optimize/Loops/Plan.lean)
can follow a view through windows, reborrows and joins. If every path
originates in a field smaller than a single group, it keeps the scalar
loop. An unknown origin cannot establish this size limit.

The [guarded loop planner](../Vive/Core/Optimize/Versions.lean) stops a
copied path at any instruction it cannot clone. Execution resumes there
in the original loop. The [projection](../Vive/Core/Optimize/Loops/Projection.lean)
retains the reached set for edge lookups and lists its members in source
order. Bounds search, certificate checking and C emission share that
order. Lean proves that checking this list covers every in-scope
predecessor obligation in the original code. The
[proof graph](../Vive/Core/Optimize/Loops/ProjectionProof.lean)
numbers the entry zero even when another member comes earlier in the source.

The [C worker](../Vive/Core/Native/WorkerBlocks.lean) can check a
complete fill or move once, on entry. A
[field countdown](../bench/optimizer/repeated-stores/README.md) that
exceeds its destination still writes each field that fits. The scalar
backedge skips the failed check of the complete span. The check stays
inside the loop if a branch can restart the run or a failed memory
access can advance to the next iteration.

A loop that repeatedly calls workers to resize or edit slot storage can
keep several descriptor fields live across a call. For an ascending unit
counter that the calls never use, the emitter can put a copy of the checked
test at the entry and keep the original at the backedge. This lets the C
compiler count down in one register. The checked graph, zero-trip test,
unsigned comparison and refusal paths stay the same.

When a guard or a resolved comparison restricts a loop, the planner
records the remaining outcomes at each reached instruction. A join
checks both the outcome and its destination, even when success and
refusal have the same destination. While following SSA definitions,
the planner marks an unfinished expression as unknown so a cyclic
dependency cannot supply a value.

To classify a trip as exact, the planner checks that only its test can
exit, that the body has no child loop, and that every instruction is
a jump or an admitted scalar operation. The [postorder traversal](../Vive/Analysis/Postorder.lean)
starts from all members and omits edges leaving the region or returning
to its header. A [proof](../Vive/Core/Optimize/Loops/LapOrderProof.lean)
shows that every remaining edge strictly decreases rank, so a two-entry
cycle inside one lap rules out an exact trip. This graph property alone
does not establish a finite count for a wrapping counter.

When following an entry condition back through a join, the planner
[looks up](../Vive/Core/SSA/Arguments.lean) just the parameters used
by the condition. Each lookup equals the corresponding entry in
the simultaneous transfer.

[Analysis](../Vive/Core/Optimize/Loops/Plan.lean) keeps the original
access sites and effects before applying resolved comparisons for
selection. A proof ties this index to the checked worker, its regions
and effect plan. Ordered validation reconstructs loop facts from that
index and the candidate’s guards. It does not inherit the scheduler’s
branch decisions. Original and translated spans both keep instruction
order, so the validator can [look up each claimed span](../Vive/Core/Optimize/Loops/Facts.lean)
by program counter. It computes translated spans once, on the first
claim absent from the original list.

Loop facts, entry checks and schedule validation share a slot array
for each worker. Lane, channel and affine candidates use it during
selection. A helper selector index is tied to the worker that owns
its input slots.
The [indexed frame](../Vive/Core/SlotTable.lean) carries a proof that
the array lists exactly the slots from the checked declaration. The
[proof for omitted lane tests](../Vive/Core/Optimize/Loops/Lanes/Bounds.lean)
uses that equality when applying bounds from the loop header.
The [affine checker](../Vive/Core/Optimize/Loops/Affine/Point.lean)
uses it to recover the exact frame size. During selection, a strip
and adjacent fusions can share a leaf projection with no fixed inputs.
Validation reconstructs the addresses of each proposed schedule from
the original instructions.

Lane maps and [stream folds](../Vive/Core/Optimize/Loops/StreamFold.lean)
use the same [traversal](../Vive/Core/Optimize/Loops/Lanes/Traversal.lean).
It tests each successor against the loop’s rank interval. All arms of
a candidate share the checked frame, entry edge and branch joins.
Traversal follows one iteration from the checked header and records its
[terms, tests and stores](../Vive/Core/Optimize/Loops/Lanes/Terms.lean).
A cursor keeps the current instruction, branch status and visit
count. The walker updates the symbolic frame independently until it
needs to save both for a split. A comparison saves the state at its
success successor. A helper saves the state at the call so the matching
arm can replay it with the same inputs. Both walkers record tests
with the operands they already resolved.

When an unresolved branch needs a join, [the search](../Vive/ControlFlow/Joins.lean)
records only reached instructions and counts each one once against the
visit budget. It finishes successors first. Their nearest common ancestor in the
postdominator tree is the first block all projected paths must reach.
A reachable cycle prevents this match. Paths with separate returns meet
at a synthetic exit. [Byte folds](../Vive/Core/Optimize/LinearByteFold/Transition.lean)
start the same search at the inner loop header and check each path
to the proposed join.

The [planner](../Vive/Core/Optimize/Loops/Lanes/Body.lean) decides which
updates can run as a group. When a helper branches on an invariant
input, [helper selection](../Vive/Core/Optimize/Loops/Lanes.lean) can
offer a plan for each tested literal. [Separation analysis](../Vive/Core/Optimize/Loops/Lanes/Separation.lean)
determines when overlapping byte streams need a runtime check.

Folding a constant branch can expose a scalar initialized on every
remaining path. When that SSA result still occupies its own slot at
the header, traversal can reuse it. A join with different incoming
values keeps its own selector.
Compare the two [field extractions](../tests/integration/typed_lanes/words.vive).

An equality test on a word field can establish a constant for later reads
through the same immutable input, even when the temporary holding the first
read is overwritten. [Constant propagation](../Vive/Core/Optimize/Constants.lean)
identifies a field by its owner’s SSA value and projection path. It keeps
only facts common to every incoming edge. At an unresolved equality
join, it looks for an incoming value defined on the refusal arm.
If that arm precedes the test, the definition must be in its first
block. Otherwise it uses the nearest arm starting at or before
the definition. Visiting the refusal arm first in these cases can
settle loop-carried values before later loops inherit them.
The [solver](../Vive/Analysis/Flow/Solver.lean) checks
the resulting table against every reachable edge. The
[translation validator](../Vive/Compiler/Optimization/FieldWords.lean) checks
each replacement using the original frame and drops a fact when the owner
changes. The [worked example](../tests/integration/checked_optimizer/snapshots.vive)
edits another record in the loop.

A retained typed slice keeps its extent and backing facts during optimization.
[Descriptor placement](../Vive/Core/Native/DescriptorPlacement.lean) lets a
private worker that lends one cell behind an optional branch receive the
slice at its existing address. Pure forwarders can do the same when every
caller supplies an address. Explicitly cold helpers and callers with both
fields already available can keep passing the value.

### Counted progressions

When an iteration observes `(origin + index * pitch) & mask` and the
mask fits in 32 bits, the low 32 bits can advance by adding `pitch`.
The counted loop starts from the actual entry index and requires both
`origin` and `pitch` to stay fixed. The original arithmetic keeps its
failure edges. The emitter substitutes the result at the mask.
[The per-visit proof](../Vive/Core/CountedAccessBounds.lean) covers the
word value at that step. Debug builds keep the original instructions.

### Scalar slices in a counted traversal

When an earlier lookup or a length comparison already proves that a
slice contains an element, the planner and the C emitter use the
same decision. The planner skips the span test for that loan. This
can remove an entire duplicate loop, as in the dimension check in
[`byte_layout_axes`](../std/strided_layout.vive).

For `for x y in left right`, the procedure checks that the two
element counts agree. The [element proof](../Vive/Core/Optimize/ElementCheckProof.lean)
then uses the loop index comparison for both slices. The equality
must hold on every path to the loads. If either count or descriptor
changes, the earlier facts about it no longer apply.

In `signed_zip`, iteration `i` reads `left[i]` and `right[i]` from two
`i64[]` inputs and writes their difference at byte offset `8*i`. The
ordered plan fits `count` **elements** in each input and `8*count`
**bytes** in the destination. When all three spans fit, the loop can
borrow both cells without another bounds test on each iteration.
The borrow must refer to the original slice and ordinal at that
instruction. A short input or destination takes the checked loop,
which writes each complete difference before the first refused access.
[Source](../tests/integration/ordered_loops/transfers.vive) · [Cases](../tests/integration/ordered_loops.py)

From the repository root, run `./dev check loops --test core/tests/integration/ordered_loops.py`.
The test replays the same copies, fills, appends, counted reads and strided
operations in Reference and C. It checks partial writes on refusal and
guards the native buffers. Additional native calls exercise typed slices
such as `signed_zip`, a destination followed by a source, and multiple
writable views.

### Fixed scalar arrays

A row can keep its coefficients and intermediate products in ordinary local
arrays. Before loop planning, [scalar replacement](../Vive/Core/Optimize/FixedScalars.lean)
indexes the uses of every private fixed array in one walk of the procedure.
For a constant, in-bounds index it can keep the cell in a scalar slot already
reserved for one of its reads. The former value of that slot must be dead
at each update. Each projected read and its loan close must have a unique
predecessor. Forwarded arrays, escaping references, dynamic indices and swaps
that return the previous cell keep their storage.

[Backward liveness](../Vive/Core/SlotUse.lean) follows both exits of a call
and the loop backedge. A local fill may disappear if every observed cell
is written first, or initialize one scalar if a single default is used.
The frame retains each live cell through the last read, including reads
after the loop. The rewritten instructions keep their original source
positions. The [two-tap map](../tests/integration/typed_lanes/maps.vive)
exercises invariant coefficients and two products per output, and
`previous_cell` observes the initial value and the last update.

### Search for the first field satisfying a masked comparison

A full traversal supplies the bound for its byte offset. For example,
the following loop rejects the first encoding of an infinity or NaN
in a sequence of little-endian binary16 values.

<!-- vive:check -->
```vive
pub fn check_samples(samples:bytes<u16le>)
  for raw in samples
    if raw.bits[..15] >= 0x7c00
      fail
```

The counter stays below the byte length divided by two, so doubling
it always fits. Both `for raw in samples` and an equivalent traversal
of `data.u16le` can use the packed search. An independent range such
as `over start..stop` still checks the offset when each item is read.

An indexed loop such as `for i in ..samples.len` can use the same search.
[Word propagation](../Vive/Core/Optimize/Constants.lean) replaces the high
word of `i * 2` with zero when it can prove that doubling `i` fits.
It uses a comparison only in a block entered solely through that edge
and only for the same SSA operand. Reading a second view still requires
that view to contain the field. If its fields are wider, the loop bound
alone may be too large to rule out overflow in their offsets.
The [optimizer certificate](../Vive/Compiler/Optimization/Words.lean)
checks a constant high word against intervals from the original frame.

A loop that skips identical bytes can test several at once. The
[predicate planner](../Vive/Core/Optimize/BytePredicates.lean) keeps
three exits distinct. A mismatch leaves the cursor on the first byte
that differed. A short view preserves the last byte read. An empty
range loads nothing. The [scan proofs](../Vive/Core/Optimize/ByteScanProof.lean)
show how the scalar traversal resumes after a matching prefix and how
a packed mask tests each byte. The [byte search library](../std/byte_search.vive)
uses this for `byte_trim_start`. Sparse storage looks for a nonzero
occupancy byte, starting at an absolute index. Both searches use
the first differing bit in memory order to locate the byte.

The [rendered search proof](../../proofs/lean/ViveProofs/Renderer/Views/Group/Seeking.lean)
replays scalar labels for each skipped byte and for the direct exit.
In `byte_find` the first match exits. The speed profile tests up to two
bytes directly if the key fits in one byte. If neither matches and
more remain, C's `memchr` searches the entire fitted span. The direct
exit takes the byte at the hit and the cursor from its address relative
to the view base. The [search model](../../proofs/lean/ViveProofs/Renderer/Views/Seeking/Library.lean)
accounts for narrowing the key and subtracting word addresses. A key
above 255 never matches. The strict loop bound lets a word search
advance its cursor safely through a checked increment, including
addition of one in either order. In `byte_trim_start` the first difference
exits. Run `./dev coverage std.byte_search byte_trim_start` from the
checkout root to see both profiles. The
[word proof](../../proofs/lean/ViveProofs/Renderer/Views/Seeking/Repeated.lean)
shows that counting low zero bits in the normalized XOR locates the
first differing byte, including on short loads padded with the key.
The helper scans chunks of up to two words. Its final chunk can
overlap bytes that already matched. The speed profile trusts this C
traversal to stay within the fitted span and report its first mismatch.

When a mismatch stays in the loop, another test can still accept it.
For example, after a space test, a whitespace scan can accept a tab.
In that case the compiler keeps the original predicate traversal. For
compound predicates, the first decisive comparison continues or breaks
the C loop. The [scan test](../tests/integration/packed_predicates.py)
uses 256 comparisons without nesting the C expression. The
[reader](../Vive/C/Views/Seeking/Model.lean) follows each emitted decision
before checking the skipped iterations.

A natural byte loop checks its window on entry. For the ordered copy,
`nativeBounds` cites [`GuardedAccess.stream_bound`](../Vive/Core/Native/GuardedBounds.lean).
Retiring the `span` flag also removes its `GuardedAccess.shared_bound`
entry from that report. The
[range planner](../Vive/Core/Range/Select.lean) uses the same loop
membership as the optimizer. It can keep a second byte worker for a
cycle with multiple entries. For example, a
[bounded copy](../bench/byte-ranges/scan.vive) can start at the store,
bypassing the header. A bound at the worker entry can preserve the
smaller loop even on that path. The
[reverse copy](../tests/integration/typed_lanes/maps.vive) `copy_before_extent`
also reads the source length to calculate each destination. When that
source supplies the sole worker bound, the planner keeps one worker
entry test and suppresses the equivalent local copy. The destination
store still checks its own address. Several checks in a worker over
owners or spans can also benefit from an entry bound.

When the stop is an input, both profiles can share an ordered byte
fill or a copy indexed by one byte cursor. A fixed parameter test
or a locally computed stop keeps the ordinary size policy. The planner
avoids copying a loop with calls and payload writes just to remove one
check, including writes inside a helper. In Lean, pass the region
effects to `Offer.ordered` and the resulting growth estimate to
`Offer.callLanes?`. For the copy, the entry tests
compare the stop with byte lengths. The size
selector prefers any smaller schedule and charges the estimate against
the growth budget. The [fill](../tests/integration/ordered_loops/transfers.vive)
keeps its minimum trip count for the call to `memset`. The scalar
copy retests its loop condition, so it needs no minimum even if the
cost report gives a break-even estimate. A failed test takes the
original loop and preserves the prefix written before refusal.

For two byte views, [`text_equal`, `prefix_exit` and `observed`](../bench/optimizer/byte-equality/cases.vive)
use ordinary indexed reads in a range or a checked `while` loop. The
[planner](../Vive/Core/Optimize/EqualFields.lean) limits a comparison
to both views and every loop bound. If the mismatch exits ignore the
cursor and the loaded bytes, `memcmp` can choose the exit by sign.
When a matching span must resume, the worker restores the cursor and
the last equal pair before testing the original header. A short second
read still sees the first assignment. If a mismatch needs its index or
either byte, the worker can skip only the equal prefix. It calls the
prefix helper when the first bytes match and a full eight-byte word
fits. If a known bound rules out a whole word, the planner leaves the
helper out of the worker.
The [Core proof](../Vive/Core/EqualFieldBounds.lean) counts the actual
header steps and shows that a checked increment passes below the bound.
For a fitted span, `Prefix.unequal_span` follows the selected loop to the
first mismatch, identifies the two bytes and cursor, and takes the
corresponding order exit. `Guard.equal_span` follows equal bytes to the
guard's stop edge. At either exit, memory and every slot except the
cursor and read destinations are unchanged. The proof allows any checked
code after the exit.
For fitted comparisons whose exits assign constants or parameter values
and return, the
[rendered-view proof](../../proofs/lean/ViveProofs/Renderer/Views/Scan/Order.lean)
relates the sign from `memcmp` to the first pair of unequal unsigned bytes.
It follows the emitted range index, checked reads and increment. The
[return proof](../../proofs/lean/ViveProofs/Renderer/Views/Group/Scan.lean)
covers both a direct export and a call to a helper. Their public slots agree
even when skipped iterations leave different scratch values.
The host library and C compiler remain trusted.

In [`first_control`](../tests/integration/packed_predicates.vive), a
read-only loop stops at the first byte below 32. When the default
speed plan selects lanes for a single comparison to a literal, the
C worker probes 16 bytes first. A failed probe goes straight to the
scalar loop. Otherwise the worker tries groups of 128, 32 and 8 bytes,
skipping widths that exceed the remaining readable span. A failed group
leaves all scalar slots unchanged for the next, smaller group or the
scalar loop.
The cost estimate covers one 16-byte group. An explicit growth budget
or lane width keeps the single-width schedule.
If every outside path bounds the limit below the entry threshold for
automatic read-only byte scans, the C worker keeps only the scalar
loop. For example, the short-input paths in [ASCII and common prefix
scans](../std/byte_scans.vive) run on fewer than eight bytes and cannot
reach the 16-byte group.
A fixed reduction also stays scalar when no full group can pass
its checks. In [`read_le`](../std/byte_width.vive) the shift count
increases by eight and must stay at most 63. The first and last
shift counts in a 16-byte group are 120 apart.
For `first_control`, the [C reader](../Vive/C/Views/Lanes/Syntax.lean)
checks the same predicate and writes in every group. Its
[execution proof](../../proofs/lean/ViveProofs/Renderer/Views/Lanes/Execution.lean)
relates their combined progress to the scalar loop.

In the same fixture, each multi-byte
lap reads a word, masks it and compares it to a literal. The
`predicate` plan covers 16-, 32- and 64-bit fields in either byte order.
It accepts a unit cursor
and an address built with wrapping addition and multiplication when the
address advances by exactly one field per lap. An ordered map holds each
written slot’s change per lap. Other inputs have zero change. Recognizing
an address with n operations takes O(n log n) time and O(n) space.

Some comparisons ask whether a set of bits are all one. For example,
`(x & 0x7fff) >= 0x7c00` holds exactly when
`(x & 0x7c00) == 0x7c00`. The [mask analysis](../Vive/Core/Optimize/PackedPredicate/Mask.lean)
recognizes this when reaching the threshold requires every selected bit
at or above its lowest set bit. Equality also works on the encoded word
if both constants use the field’s byte order. This saves a conversion
per field. [The proof](../../proofs/lean/ViveProofs/Optimization/PackedPredicate.lean)
covers the change of predicate for every input word and both branch
outcomes. Other comparisons use the decoded value.

Two scalar probes handle early hits. The
[C worker](../Vive/Core/Native/PackedPredicate.lean) clips the
remaining trip count to complete fields. It searches 64 bytes at a time,
then tries batches of 32, 16 and 8 bytes and checks the remaining fields.
A batch with a hit stops the search. If the caller needs the position or
value, a full batch is narrowed to the first half containing a hit. The
worker restores the first match, or the last completed field on exhaustion
or a short read.

The [stride certificate](../Vive/Core/Optimize/PackedPredicate/Stride.lean)
shows that replaying the final loaded field reconstructs every word slot from
the preceding laps. The [range model](../Vive/Core/Optimize/PackedPredicate/Range.lean)
proves that arbitrary partitions preserve the first hit or refusal. After
clipping to the available bytes, a run shorter than the requested count
ends at the first incomplete field.
The model also shows that the trip limit is stable and the cursor and byte offset advance
without wrapping inside the clipped prefix. Matching the checked instruction
path and emitting its C schedule remain trusted steps. The
[export check](../tests/integration/packed_predicates.py) exercises each exit
with live cursor, byte offset, raw field and masked value.

### When a check can disappear

An ordinary bounds check can disappear if the compiler proves that the unsigned index plus the full logical width fits the current descriptor on every path to the access. The [validator](../Vive/Core/Optimize/Elision.lean) checks the proposal after call specialization and records its reason in the [bounds table](../Vive/Core/Optimize/Elision/Table.lean). The [native selector](../Vive/Core/Native/GuardedAccess.lean) matches the storage kind, view, index and width of the emitted operation to the validated site. A byte store may also need a value check.

[Bit demand](../Vive/Core/Optimize/BitDemand.lean) traces the bits the
caller uses back through SSA values. The [mask rules](../Vive/Core/Optimize/BitDemand/Masks.lean)
track the first and last byte containing any of those bits. A shorter
one-, two- or four-byte load must cover the whole interval and fit
inside the original read. The
[read plan](../Vive/Core/Optimize/BitDemand/Plan.lean) gives the renderer
the original layout, physical layout, byte offset and result shift.
The [selection proof](../../proofs/lean/ViveProofs/Renderer/ByteAccess/Demand/Selection.lean)
checks coverage and byte order using word arithmetic. The
[load proof](../../proofs/lean/ViveProofs/Renderer/ByteAccess/Demand.lean)
applies those facts to a backed byte view.
Forward maps keep the declared input layout in their scalar loops. This
lets the [element proof](../bench/packed-lanes/README.md) compare both
paths using identical mapper arguments, even when the mapper uses only
a few bits of the sample.

For `x & 255`, the planner uses the literal's zero bits to restrict the
mask on `x`. It can skip looking up `x` to refine the mask on the
literal because only SSA uses receive masks. If the worker has a join
and a backward branch target, it keeps the query order. The first
query in a cycle seeds the cache with provisional word bounds.

A shift reverses the observed bits through each possible count. When
all 64 counts are possible, a left shift needs every bit down from the
highest observed bit. A right shift needs every bit up from the lowest.
The [shift proof](../../proofs/lean/ViveProofs/Optimization/BitDemand/Shifts.lean)
shows these masks equal the union over all counts, including an empty mask.

The [independent audit](../Vive/Core/Optimize/BitDemand/Audit.lean)
uses the [backward worklist](../Vive/Analysis/Backward.lean) to propagate
slot demands within each worker. If a worker needs more input bits,
the audit revisits its callers. If a caller needs more bits on a
success or refusal edge, the audit revisits that callee. It combines
entry masks for formals that use the same caller slot and keeps the
two exit masks separate. Once the masks stabilize, the audit checks
every site's demands and selected window against the table. It uses
the [indexed range check](../Vive/Core/Typing/Indexed.lean) to visit
slots and bytes without allocating their index lists.

For example, masking a four-byte field with
`0x00ff00ff` leaves the load intact so the native compiler can combine
adjacent lanes. [join_tags](../tests/integration/checked_optimizer/accesses.vive)
uses just the high halves of two fields to write a four-byte field.
The [read width analysis](../Vive/Core/Optimize/Loops/ReadWidths.lean)
looks up each span or derives its step from the counted column when
the starting address is unknown. The renderer can keep these reads
contiguous when their signed steps match, each advances by a full
field and both feed a store of the same little-endian layout (2, 4
or 8 bytes). The check still requires the full logical width.
A packed three-byte field never requires a fourth byte.

An input byte view can be empty. If the procedure indexes it at just one
site and never reads its length, the solver skips the ordinary search
for that site. A loop preflight can still establish that the access fits.

For the remaining loads and stores, the solver starts at each final access.
It indexes the control-flow edges first. Two exits of an assignment can
share a predecessor when the destination, write set and rules are identical.
The search keeps pending prerequisites on an explicit stack. A distant
guard can establish a bound across a long chain of assignments without
nesting a host call for each edge. A bound already established at a predecessor
can cross an edge that leaves its variables untouched. When following
a loop through another indexed access, the solver also tries carrying
the unchanged bound first. If that fails, it tries the reductions in
their original order. A failed reduction can update the search state.

A jump just carries the goal. So does a scalar assignment if there are
no multiplier hints and the goal omits the destination. In both cases
the [edge proof](../Vive/Core/Optimize/Elision/Alternatives.lean) shows
that the ordered list has only this one alternative. If the first incoming
edge has a single prerequisite, the solver uses its margin directly.
Later edges can reduce that margin. The solver checks a tighter bound
against every incoming edge before recording it.

For a proved access, `vive opt inspect FILE ROOT --at PC` follows the first
alternative that the recorded facts justify on each incoming edge.
When a source selector matches several accesses, their traces reuse
the same instruction effects.

Suppose `src[j]` succeeded. That tells us the view contains at least
one byte. It gives no upper bound on an independent index `i`. The [input trials](../Vive/Core/Optimize/Elision/Trials.lean)
use a small value for `i`, its neighbor and a large value. The neighbor helps when
wrapping sends the largest input back to a small index. A trial against a
view's extent applies only at an indexed access to that view. On the first
applicable query, the solver propagates all three values through binary
operations with one varying input and stores the results once per
instruction. For `(base +% i) *% 2` it can hold `base` fixed. For `i +% i`
both operands move together.

If a trial would exceed the available extent, the search can stop and
retain the check. Comparisons restrict which inputs can vary. When a
computed test depends on an input, the search follows the test's SSA
definitions and excludes that input from independent trials.

For a list of packed fields, an earlier read of the same view at a
larger offset can prove that a later read fits. An earlier read of a
different view gives no upper bound on its length. Without an entry
assumption, the search stops as soon as it needs such an upper bound.
It also stops when subtraction leaves a negative constant and no loop
hints can alter it. This avoids walking back through the same earlier
reads for each field.

Suppose two paths check for at least 8 and 16 bytes before they
join. A one-byte read at offset zero leaves at least seven bytes
to spare on both paths. The solver proposes the stronger eight-byte
bound and checks it on every incoming edge. Later reads can reuse
that fact while the extent stays unchanged. For inequalities of the form
`terms + offset ≥ 0`, a smaller offset gives a stronger bound on the
same terms. [`Row.entails_iff`](../Vive/Core/Optimize/Elision/Certificate.lean)
states exactly when a row justifies a demand. Offset 8 still needs
a check. Before the first possible loop header, every predecessor has
a smaller instruction number. The search records a fact there only
after checking its predecessors. Inside a cycle, a search can depend
on a provisional fact, so new proofs clear failed root questions.

[The exclusion proof](../../proofs/lean/ViveProofs/Optimization/Elision.lean)
shows that neither shortcut rules out a bound the verifier could justify
at a reachable instruction. That result covers the two structural tests
above. For a native worker, the search also skips a demand that a view
contain at least 2⁶⁴ elements. Combining a field width with the overflow
check on its start can produce such a demand. This shortcut, sampling and
search order can still miss a proof. To remove a check,
the validator must still establish every required fact on every incoming
edge.

At or after a loop header, several accesses can require successively
longer prefixes of the same view. The
[search](../Vive/Core/Optimize/Elision/Flow.lean) tries the longest
fixed prefix at the first loop header, then at the access that needs
it. A bound of 64 bytes, for example, can justify eight 8-byte stores
into the same SHA-512 state view. The search then
visits all the original accesses and proposes a table of inequalities.
The [checker](../Vive/Core/Optimize/Elision/Certificate.lean) tests the table against
the [address effects](../Vive/Core/Optimize/Elision/Address.lean) and
[instruction rules](../Vive/Core/Optimize/Elision/Rule.lean).
At a call, a slot can appear in more than one argument position. The
[call index proof](../Vive/Core/Optimize/CallIndexProof.lean) shows that
the write list keeps each occurrence in a position the callee may replace.
Workers with ordinary indexed accesses share an
[address plan](../Vive/Core/Optimize/Elision.lean). It groups positions
[by callee](../Vive/Analysis/NameIndex/Group.lean). When an actual may
change, the first query follows that callee's forwarding edges and checks
address preservation on success and refusal. Later queries reuse the
result. `Frames.claim_eq` shows that each requested claim agrees with a
single solve over all requests.
[`AddressPlan.callWrites_eq`](../Vive/Core/Optimize/ElisionProof.lean)
proves that each call in an indexed worker has the same ordered write
list under the shared plan as under that worker's individual plan.
The [reduction proof](../Vive/Core/Optimize/Elision/RuleProof.lean)
justifies subtracting a rule from a required inequality.

If none of the slots observed by a [form](../Vive/Core/Optimize/Elision/Form.lean)
can change, its value stays the same across the edge. The
[frame and reduction proofs](../Vive/Core/Optimize/Elision/RuleProof.lean)
justify this step and the subtraction of an instruction rule from an inequality.
[Inspect the proof](../tools/optimizer.md#explain-a-missing-bounds-check)
or [measure compilation](../bench/optimizer/README.md).

Successive fields can require increasingly strong bounds on the same
cursor. The search records the largest instruction number it visits,
including failed alternatives. When it cannot prove a bound at site
`i`, it can reuse that miss if all the predecessors it visited were
strictly before `i` and that prefix had no provisional facts. The
planner keeps at most one failed demand per site for an index, one
for an extent and one for a relation between the two. A later
demand with the same terms and a smaller constant requires a stronger
bound, so the planner can decline it too. New evidence takes priority,
and changes to an earlier prefix invalidate the saved misses.

The [loop entry analysis](../Vive/Core/Optimize/Loops/EntrySpan.lean)
first walks backward from each unresolved loop entry. It groups questions
about distances between values across the procedure so that several loops
can share one [difference solver](../Vive/Core/Difference/Plan.lean) replay.
It retains answers at the requested instructions and releases the solver's
intermediate states. Each loop still needs a proof at every incoming edge.

The [entry arithmetic proofs](../Vive/Core/Optimize/Loops/EntrySpanProof.lean)
cover exact subtraction, field bounds and the separation of row starts.
A counted loop reading a field of `width` bytes at `i * stride` needs
the last active field to fit. When `count ≤ source.len / stride` and
`width ≤ stride`, every `i < count` satisfies
`i * stride + width ≤ source.len`. Successful division establishes
a positive stride for byte accesses. A wider read can use a preceding
comparison to establish its minimum stride. The planner follows the
count and stride through incoming SSA arguments and checks that the
source extent survives each edge, including calls and refusals. It
shares the lazy predecessor index with other entry queries and records
which product guards are proved. For a constant `stride ≥ width`, a
remaining guard tests `count ≤ (source.len + (stride - width)) / stride`.
The last record can omit its trailing padding. If the unsigned addition
wraps, the capacity can only shrink. The original loop handles any
count the guard rejects. For adjacent cells the test simplifies to
`count ≤ source.len / width`. See [the capacity proof](../Vive/Core/CountedAccessBounds.lean).

For a strided load immediately accumulated with word addition, AND, OR
or XOR, the counted plan can offer an adjacent loop. It first checks that
the index is active, then tests whether the byte stride equals the width.
The common footprint test then uses the literal width, giving the C
compiler a constant step in the copied lap. The original strided copy
covers other pitches. A short view reaches the checked loop and its
original refusal continuation. The planner charges for the extra stride
test and the second copy of the lap.

| Access | What establishes its bound |
| --- | --- |
| Ordinary or specialized worker | The [worker proof](../Vive/Core/Native/BoundsProof.lean) follows [retained inputs](../Vive/Core/Optimize/ReturnBounds/Frame.lean) through selection. [Incoming extents](../Vive/Core/Optimize/Loops/IncomingProof.lean) account for repeated arguments and subviews. [Direct calls](../Vive/Core/Native/CallBoundsProof.lean) establish specialized conditions from the caller's frame. [Provider inspection](../Vive/Core/Native/Bounds.lean) lists [per-exit promises](../Vive/Core/Optimize/ReturnBoundsProof.lean), including any the linked provider must uphold. |
| Guarded copy | The [guarded proof](../Vive/Core/Native/GuardedBounds.lean) follows the tested extent and actual path. An external entry recomputes the guard. A [helper](../Vive/Core/Optimize/Elision/StreamCalls.lean) may write the payload if the descriptor survives on continuing edges. If the same slot goes to two parameters, both must preserve it on that exit. A window at either position prevents this exemption. For ordered streams the wrapping cursor must match the source index on every iteration. |
| Affine nest or packed transpose | The [point checker](../Vive/Core/Optimize/Loops/Affine/Point.lean) and renderer share the instruction and counter order. The [proof](../Vive/Core/Optimize/Loops/Affine/PointProof.lean) covers packed transfers and scalar fringes inside the tested rectangle. |
| Rows in byte views | The [row planner](../Vive/Core/Optimize/Loops/Lanes/Pitched.lean) recognizes each stream's fixed origin and signed pitch. The preflight fits the complete rows in each view. Overlapping views need equal pitches and compatible windows in the first row. For ordinary and paired cells, [the bounds proofs](../Vive/Core/Optimize/Loops/Lanes/AccessProof.lean) establish capacity and same-row separation from the tested windows. They rely on the planner recognizing the source addresses and the native code carrying out the test. The native compiler chooses how many cells to group and interleave. The loop retains row order. A short or conflicting window falls back to the original checked path and preserves earlier writes. |
| Hash directory | The [geometry check](../Vive/Core/Native/StorageBounds.lean) proves directory reads fit. A [successful cell borrow](../Vive/Core/Optimize/Loops/Storage/CarryProof.lean) can justify reading the next link ahead of a comparison. The linked cell itself keeps capacity and occupancy checks because publication analysis has limited information about prior mutations. |

These proofs establish address bounds at covered accesses, including visits before an early exit. Equivalence of other rewrites needs its own argument. C control flow, descriptor representation, foreign providers, linked object publication, the runtime and downstream compilation remain trusted. See the [proof inventory](../Vive/Core/Proofs.lean) for each modeled claim.

## Proving word arithmetic safe

In [`color_cells`](../tests/integration/typed_lanes/maps.vive),
`i < dst.len >> 2` gives `i` an upper bound. An `if` changes the
color but leaves `i` alone. At the join, `4 * i` still fits in a
word. In `relative_cells`, dividing the byte length by eight gives
the same guarantee for an eight-byte cell.
The [stored-word analysis](../Vive/Core/StoredWordPlan.lean)
can carry either operand's upper bound to the other when the taken
edge proves their order. The loop planner consults that bound while
collecting accesses, so it avoids a second loop just to test for overflow.
To decide whether to run this analysis, the planner scans the procedure
once in reverse. Each loop header can then find a multiplication of its
cursor or a load indexed by a different word without revisiting its body.

[Word facts](../Vive/Core/SSA/WordFacts.lean) combine the
[interval and bit-mask rules](../Vive/Core/SSA/WordFacts/Domain.lean)
with [predicates and overflow tests](../Vive/Core/SSA/WordFacts/Context.lean)
from the checked SSA graph. Queries use the graph's shared parameter
index when they reach a join. The entry block has an unconditional
incoming path, so a query there cannot assume a comparison on a
backedge and needs no guard index. Other blocks inherit a predicate
only from a single comparison edge. A failed window preflight and
a refusal by the callee reach the same target. Either rules out a
unique comparison there.

The [word query](../Vive/Core/SSA/WordFacts/Query.lean) saves unfinished
calculations on a stack. It reads operands in order and skips the
unchosen arm when it can decide a selection. A dependency on a pending
key sees the full word range. The result preserves the caller's earlier
answers and [replays](../../proofs/lean/ViveProofs/Optimization/WordFacts/Replay.lean)
in any extension of the resulting cache.

The checked product of two variable words must have a zero high half.
With a literal factor `k > 1`, both `i * k` and `k * i` first test
`i <= word.max / k`. Packed cell indexing uses the same bound with the
field width as its factor. Multiplication by zero or one cannot overflow.

A sum of two variable words must be at least the first operand. A literal
addend `k` bounds the other operand by `word.max - k`.

A successful integer cast to `word` preserves the source type’s upper bound. For example, the product of two `i32` values successfully cast to `word` has a zero high half. If a cast refuses, the destination keeps its earlier value. When `i` starts at zero and advances by one, fitting the address range `base + i` also proves that its addition fits.

A checked word shift `x << k` requires `k < 64` and `x <= word.max >> k`.
For a literal count the compiler calculates the limit once, so the worker
can test `x` directly. An invalid count refuses even if `x` is zero.

The forward word analysis and the [backward bit-demand proof](../../proofs/lean/ViveProofs/Optimization/BitDemand/Operands.lean)
both use `SSA.WordFacts.Matches` for inclusive bounds and masks of known zero and one bits.
`through_iff` shows that an observed bit and all lower bits are in the carry mask.
`through_at` shows that the mask used for an upper endpoint contains bit `i` exactly when `2^i` fits beneath that endpoint. For matching inputs, `binary` covers every word operator, `divmod` bounds both results on success and `comparison` proves each decided branch has the same truth value in Reference. `refine_` shows the taken edge preserves the meaning of the refined operand. These are local transfer laws. Applying them at a particular instruction requires facts for its incoming values. [Mask](../Vive/Core/SSA/WordFacts/Mask.lean) · [Transfer proofs](../Vive/Core/SSA/WordFacts/Transfer.lean)

The translation validator can establish these incoming facts from the checked program. `Optimization.Intervals.onVisit` derives bounds at a visited instruction from the worker’s proved constant parameters and a path whose steps preserve the number of slots. At a join it keeps facts shared by both paths. Calls carry facts for slots whose values the corresponding return preserves. In a loop, it widens differing bounds and checks the resulting table against every edge. `Intervals.folded` derives the original comparison’s result at that point, so the optimizer certificate can justify the single emitted successor. [Reached states](../Vive/Compiler/Optimization/Intervals/History.lean) · [Branch rule](../Vive/Compiler/Optimization/Intervals.lean)

`Intervals.Program.decided` follows the whole call graph without an incoming parameter assumption. It computes the bounds at each helper entry from the actual operands of every reached caller, including recursive calls, windows and sibling launches. A second closed forward solution carries those bounds through the helper. Under the selected provider contract, a decision from that solution is true of the two words read at the actual comparison. [Call arguments](../Vive/Compiler/Optimization/Intervals/Arguments.lean) · [Interprocedural proof](../Vive/Compiler/Optimization/Intervals/Program.lean)

When a comparison chain chooses a bit for a 32-bit bitwise operation
in a loop, [BooleanMasks](../Vive/Core/Optimize/BooleanMasks.lean)
groups tests that share a suffix. The first matching group supplies
the bit. The last comparison decides if no group matched.
[The execution proof](../Vive/Core/BooleanMaskBounds.lean) relates the
assignment to the original branches and establishes that each register
read by the eager tests holds a word. The emitter combines the tests
without recursive descent and writes the destination after all reads.

A caller can also supply the constant that makes a branch arm eligible for the literal select. `LiteralBranches.assignments?` recovers both original operands and their common destination, including an optional jump after either assignment. `Expansion.literals` replays the chosen assignment with a read from its original slot. Validation uses the proved caller context when matching that operand against the literal in the fused select. For two literal assignments the emitted mask toggles every bit on which the words differ. [Source sequence](../Vive/Compiler/Optimization/Fusion.lean) · [Mask proof](../../proofs/lean/ViveProofs/Renderer/Words/Blend.lean)

A chain of equality tests on one word can select several constant results in one [packed table](../Vive/Core/Optimize/ResultTables/Plan.lean). Each arm writes the same ordered slots and reaches a shared continuation or a return with the same status. The planner counts incoming edges and follows private jumps and literal writes. Grouped keys can share a single assignment followed immediately by a return. Each comparison records its writes and both destinations. A longer shared tail stays in the continuation. Starting at each head, the planner collects compatible comparisons in successor order, even when their instruction addresses run backwards.

[Surface](../Vive/Surface/Frame/Statements.lean) can reject a key
before trying the arms of a literal match. A complete interval needs
only a range test. If the interval has holes and fits in a word,
a bit mask can reject the gaps. The [Framed reader](../Vive/Compiler/Correspondence/Framed/Bitmap.lean)
checks that either proposed test accepts exactly the written keys,
including a window ending at the largest word. Dynamic patterns preserve their order.

The lookup replaces decisions with a bound, a row read, an optional hole test and extraction of the result fields. Six arms is a conservative starting point for that fixed work. A linear chain of six tests averages 3.5 comparisons on uniform hits and takes six on a miss. A uniform payload stays a membership test. Smaller chains still use the existing literal select and ordinary C branches. The smallest fitting unsigned type stores each row.

A partial table has a membership test and a fallback. The planner
keeps the window to four rows per key. Zero marks a hole. Offsetting a
real zero payload can widen the row.

For a literal table, the [lookup reader](../Vive/Core/Optimize/TableScans/Lookup.lean)
checks the load and both returns. The [Reference proof](../Vive/Core/Optimize/TableScans/Execution.lean)
shows that the worker returns in two steps. It replaces the key with the
selected word on success and leaves the key in place on refusal.
When the caller's SSA graph gives a literal key, the same reader can
replace the call with a literal assignment or a jump to the refusal edge.
[Table.constantRead](../Vive/Compiler/Correspondence/Iteration/Lookup.lean)
shows that the replacement preserves the outcome and frame when that
literal agrees with the live key.

A local literal table or a packed result table can omit its array when
every row equals `first + step * index` modulo 2⁶⁴. The
[progression check](../Vive/Core/Native/Progression.lean) visits each row
at most once. The [C reader](../../proofs/lean/ViveProofs/Renderer/Workers/Tables.lean)
accepts a stored value or the matching unsigned calculation. Both use the
same index, bounds and decoding rules. Shared byte data keeps its named storage.

A sparse match that returns literal rows on every path can use a total
table. The wildcard fills every gap and one extra row at the end.
Subtracting the first key gives an unsigned index. Clamping it to the
last row handles both ends, including a key below the base. This takes
one lookup and removes the membership test.

For `k` keys and a hit row of `b` bytes, the total table can use
`max(4 × k × b, 8 × (k − 1))` bytes. The larger budget for small
results allows one word per comparison removed and reserves one for
the lookup. The [size estimate](../Vive/Core/Optimize/ResultTables/Widths.lean)
charges for the extra row and any widening due to the wildcard.
The source checker replays the wildcard's writes through its successful return.

The [source checker](../Vive/Core/Optimize/ResultTables/Check.lean) follows comparisons, jumps and literal writes. An erased proof connects the current instruction back to the start, so [long chains](../tests/integration/integers/scalars.py) can use the same stack frame throughout the replay. At the default exit every row must have a tested key or decode to the fallback. The resulting claim covers every input word, including gaps and values outside the window. The [worker reader](../Vive/Core/Native/ScalarC/Results.lean) checks the parsed C table, arithmetic, writes and labels. Its [execution theorem](../../proofs/lean/ViveProofs/Renderer/ResultTables/Group.lean) relates each reached C block to a positive, bounded number of typed Reference instructions, preserving the caller stack, output slots and return status. The bound also covers paired products in the same worker group. A [hosted call](../../proofs/lean/ViveProofs/Renderer/Hosted/Transitions.lean) keeps the same provider response across the intervening ordinary instructions. These theorems apply to the accepted parsed scalar workers under their storage and typing assumptions.

In a worker without loops, parallel entries or debugging, the emitter
follows the successors of the selected lookup. It omits original arms
that no other path reaches. If two arms share an exit, the
[C reader](../Vive/Core/Native/ScalarC/Results.lean) checks that the
surviving return publishes the same success or failure. A branch
that enters either arm directly keeps its writes.

When a dispatcher has both fixed and varying selectors, the
[call planner](../Vive/Core/Optimize/ContextCalls.lean) groups the fixed
selectors. If one selects a single call and returns its success or refusal
unchanged, the planner can inline that route. Other sites still use
the dispatcher. In [this example](../tests/integration/packages/Effects.lean),
`dispatch(2 3)` and `dispatch(2 x)` share the same route even though their
other arguments differ.

A helper might take different literal modes at different sites, so no
mode is common to all its calls. If the planner cannot group a loop
that calls such a helper, it traces the caller’s local values at the
loop header. A mode must agree on entry and every backedge. The grouped
iterations can then choose a single arm of the helper. For example, one
loop can call a shared operation with a minimum selector and another
with a maximum selector. Neither needs a separate implementation.

A loop and a helper use the same [evaluator](../Vive/Core/Optimize/Loops/Lanes/Helpers.lean)
for a branch on a computed word. In [`conditional_map`](../tests/integration/typed_lanes/maps.vive),
each byte below 128 must pass a guard. A larger byte becomes `255 -% value`.
The planner follows both arms to their next shared instruction. It
selects a value per lane and applies the guard only to lanes taking
the first arm. The same rule handles `if !n then n = 65536`.

The planner can evaluate both arms only if the speculative operations
are safe. A conditional payload read or a change to floating-point
status needs its own schedule or the original branch. If a checked
guard fails, the scalar loop resumes at the start of the group and
publishes just the prefix before the failure. The first dynamic
branch builds a graph of the reachable instructions of that
iteration. In a helper, the graph starts at the first comparison
that the caller's arguments leave undecided. A loop in an arm already
ruled out stays outside this graph. Later branches reuse its joins.
The planner keeps pending branches and calls on a work stack. Each
arm has its own names, guards and stores. Both arms share one
expression graph and one visit allowance.
A reachable cycle or a graph larger than the planning allowance
prevents grouping. As with other grouped loops, the C reader can
cover the scalar schedule without covering the faster one. To check
the scalar worker, use `vive coverage FILE ENTRY --without loop-lowering`.

In [`payload_width`](../tests/integration/typed_lanes/maps.vive),
each call to `payload_word` starts by choosing a two- or four-byte
read. The planner maps that comparison to the caller's arguments.
If it cannot combine the reads in one iteration, it tries each
successor separately. Both iterations must preserve the operands
and agree on the comparison. The call still admits its windows in
source order. If the read layouts differ, the caller can pick the
loop once and check the span required by that arm.

With just 67 bytes for 17 four-byte reads, the caller falls back to
the checked loop. It [writes 16 words before refusing](../tests/integration/typed_lanes/map_masks.py).
`alternating_width` changes the flag after each write, so it tests
the flag on each iteration.

For `payload_width`, the graph proofs still apply. The independent
C reader certifies the scalar schedule in the size and unoptimized
profiles. Its `renderedViews` claim does not yet cover the optimized
two-layout schedule. The [coverage report](checked-declarations.md#check-proof-coverage)
distinguishes these profiles.

For a loop-carried value, the [arithmetic planner](../Vive/Core/Optimize/Loops/Arithmetic.lean) bounds each required expression by `a*x + b` in mathematical integers. When `x ≤ n` leads to adding the literal `k = 2⁶⁴−1−n` to `x`, bounding `x + k` covers the check. The planner takes the largest initial value and covers every backedge. Folding a byte into `r*x + byte` needs the bound `r*x + 255`. A proof covering all trips applies to the original loop. If the proof covers only a limited number of trips, an ordered version tests that limit on entry. Longer inputs run the checked loop, where leading zeros can still produce a valid result. Inspect the number of proved tests and the trip limit in the report.

The [field range planner](../Vive/Core/Optimize/Loops/FieldRanges.lean) can infer a candidate width from narrow writes to full-width fields. It tests invariant inputs once and the actual fields as it reads them. A wider field resumes scalar execution at its read so that earlier writes stay visible. A refusal that rejoins the loop can bypass a test, so only a straight successful path qualifies.

### Choose the last stored result

An initialized, loop-invariant comparison can select which value the
last stream stores. Native emission chooses the arm before the loop.
Each arm keeps the original reads, floating-point operations and checks
and writes its chosen value into the output and any register that
carries the selection out of the loop.

### Divide each element by the same word

When both operands of `divmod` fit in 32 bits at the instruction, native
emission uses 32-bit unsigned division and remainder. The bounds can
come from loads, literals or earlier operations. A zero divisor takes
the failure edge before either result is written.

In a counted loop, `divmod q r n d ?` can reuse a multiplier across
iterations when `d` is an invariant register and `n` varies. The test
for zero still precedes the calculation. A refused iteration leaves
earlier writes visible. Other paths use ordinary division. So do literal
divisors and divisors fixed by a loop guard, which the C compiler can
simplify as constants. It can hoist the multiplier for a runtime divisor
and choose the machine instructions.

For a full word, the high half of `n * (word.max / d)` gives a trial
quotient. If the remainder is at least `d`, increase the quotient by
one and subtract `d` from the remainder. For a dividend bounded by
`u32.max`, a scaled reciprocal and a bias give the exact quotient
with one widening product. The divisor may still be 64 bits.
[The arithmetic proofs](../../proofs/lean/ViveProofs/Arithmetic/Word/Reciprocal.lean)
establish both formulas over natural numbers. The [native row
test](../tests/integration/typed_lanes/words.vive) exercises the C
implementation, including zero and partial output.

### Limit a shifted distance

The loop in [`distance_bins`](../tests/integration/typed_lanes/words.vive)
uses `min((x -% first) >> 2, limit)`. If `x < first`, wrapping
subtraction produces a high value that belongs in the last bin.

The compiler can do the comparison in a narrow lane of `w` bits
when `x < 2^w` and `first + 4*limit ≤ 2^w`. An underflow still
reaches the ceiling in that lane. This lets the loop cap the
difference at `4*limit` before shifting. Other uses of the same
subtraction keep its full value. The [proof](../Vive/Core/Optimize/Loops/Lanes/WordProof.lean)
covers any constant shift and bounded per-lane origins and limits.

### Save every running minimum or maximum

In [`running_peak`](../tests/integration/typed_lanes/words.vive),
each output depends on the largest key seen so far. The
[prefix planner](../Vive/Core/Optimize/Loops/Lanes/Scan.lean) accepts
one 32-bit stream of keys, one minimum or maximum and one output
stream. The key can use typed unsigned comparisons, shifts, bit
operations and wrapping arithmetic. A single loop can choose the
input direction once and read either forward or backward.

The planner checks which parts of the calculation need every bit.
For example, the low 32 bits of a product depend only on the low
32 bits of its operands. A comparison or a right shift can depend
on the high bits too. The planner uses 32-bit lanes only when the
values that need every bit fit, each shift count is below 32 and
any checked conversion succeeds.

The [implementation](../Vive/Core/Native/PrefixLanes.lean) tests
four groups together. If no key improves the previous result, it
fills them with that result. Otherwise each lane combines values at
distances 1, 2, 4 and so on. The last winner seeds the next group.
The [prefix proofs](../Vive/Core/Optimize/Loops/Lanes/PrefixProof.lean)
show that both paths produce every result of the ordered fold.
The native compiler chooses how to implement the shuffles.
Overlapping streams, wide inputs and the tail use the checked loop.

### Save a running AND, OR or XOR

[These scans](../tests/integration/typed_lanes/words.vive) combine each
input with the previous result. They can apply an invariant XOR mask
to every store. The next step always uses the unmasked result.

A shuffle combines adjacent prefixes within a 16-byte vector. The
last cell seeds the next vector. When there is no previous cell, XOR
and OR use zero. AND uses all ones, or complements the inputs and
computes OR. This avoids counting the first cell twice.

| Input and output | Cells per vector | Cells per loop backedge |
| --- | ---: | ---: |
| `u8` | 16 | 16 |
| `u16le` | 8 | 8 |
| `u32le` | 4 | 16 |

Each vector writes before the next one reads. If a write could change
a later input in the **same vector**, the loop uses scalar order.
It also uses scalar order for a short tail, a mask that does not
fit the cell or an oversized OR or XOR seed. Wider cells need a
little-endian host for the shuffle path. The [Lean proof](../Vive/Core/Optimize/Loops/Lanes/PrefixProof.lean)
covers the prefix arithmetic. The C compiler implements the shuffles.

### Save a running sum, difference, product or ordered key

A scan can start with an input cell and then combine each subsequent
cell with the carried value. The planner recognizes the same checked
read in both arms of the first-iteration test. For sums, differences,
products and bitwise operations, a mask on the carry lets each shuffle
run at the width of the cell. A separate store expression can apply
the same operations before writing the result. Subtraction sums the
negated inputs. When ordinal zero takes the first input directly, the
seed for that sum is twice the first input. Other starting ordinals
retain the incoming carry.

[The modular carry proof](../Vive/Core/Optimize/Loops/Lanes/PrefixProof.lean)
uses the width of the decoded integer cell. It covers every integer layout.
[The planner](../Vive/Core/Optimize/Loops/Lanes/Scan.lean) looks for this
schedule on contiguous `u8`, `u16le`, `u32le` and `u64le` streams.

A common XOR bias on the operands of a comparison orders the keys.
For example, flipping the sign bit puts signed integers in unsigned
order. The minimum or maximum scan compares these biased keys, then
decodes the selected key before each store. It checks that the bias
and the initial key fit the cell.

Both forms use the bitwise scan's grouping, overlap test and checked
tail. For 32-bit products each group contains sixteen scalar updates
in source order. The
[arithmetic proofs](../Vive/Core/Optimize/Loops/Lanes/PrefixProof.lean)
relate the low bits of the [source recurrences](../tests/integration/typed_lanes/words.vive)
to the output of the shuffle network. The C reader also follows a terminal,
in-place byte scan such as these [running differences](../../proofs/lean/checks/ViewC.lean).

<!-- vive:check -->
```vive
pub fn differences(edit data:mutbytes, first stop seed:word) -> out:word
  carry := seed
  for i in first..stop
    value := data[i]
    carry = if i != 0 then (carry -% value) & 255 else value
    data[i] = carry
  return carry
```

The reader checks the shuffle and carry indices, the store and
the scalar continuation. It recognizes addition, subtraction,
multiplication, OR and XOR followed by a byte mask. A direct
comparison such as `word(value != carry)` can replace the masked
arithmetic. The reader checks both Boolean samples and the guard
on the initial carry. If ordinal zero copies the raw byte, the next
lane must compare with that whole byte. The reader checks
[the dispatch](../../proofs/lean/ViveProofs/Renderer/Views/Group/Prefix.lean)
with and without the shuffle. The whole-call speed model assumes
unsigned byte vectors and `__builtin_shufflevector` are enabled.
The C compiler implements these operations. A true vector comparison
sets all bits in its lane, and a false comparison clears them.

Other schedules, including separate offsets, key comparisons and
wider cells, can report `renderedViews` as unsupported for speed.
Run `vive coverage FILE PROC --without loop-lowering` to check
the scalar path separately.

The same operations work for 64-bit cells. The native schedule
groups scalar updates for the full-width product and extrema.
For a fixed operand such as a bit mask, the group broadcasts that
operand after publishing the optional first cell. For example,
`state = if !i then x else (state ^ 255) & 255` alternates the
initial byte and its complement. `Prefix.Narrow.fixedCarry` applies
the same modular carry proof to this stream. For a fixed addend or
XOR mask, the worker can reverse one update to find a seed just
before the first input. One operand now works for the entire tile.
An even number of identical XOR updates restores the incoming carry.
The [seed and carry proofs](../Vive/Core/Optimize/Loops/Lanes/PrefixProof.lean)
also apply when the result narrows to the width of the stored cells.

### Store a running predicate

When each update returns zero or one, two values describe a cell's
effect on the state. Call its output for incoming zero `g`. If its
output for incoming one differs, the cell propagates the previous bit
by XORing it with `g`. Otherwise the output is always `g`.
The compiler combines these two facts for successively longer
intervals, using the same shuffles as a running sum. It evaluates the
first cell and its successor directly when the source initializes
the state from that cell. Other starts need a boolean seed for the parallel prefix.

The planner checks the result bound and the widths of all comparison
operands and shifts. All of the scan's loads, overlap conditions,
stores and tail use the input cell width. The
[examples](../tests/integration/typed_lanes/words.vive) cover signed
ordering and toggling. The [proof](../Vive/Core/Optimize/Loops/Lanes/PrefixProof.lean)
shows that every prefix, including its outgoing carry, equals the
sequential updates. If the planner admits the rule and the scalar
lane evaluations succeed at the sampled states, the
[bound proof](../Vive/Core/Optimize/Loops/Lanes/Bounds.lean)
establishes that later results are bits. The speed export can fall
outside the independent C reader, as with other vector scans.

A helper can choose the update from an input that stays fixed across
the loop. When ordinary planning fails, the planner tries literal
values from the helper's comparisons. Each known value gets the
same analysis as a source-level specialization. At entry, the worker
selects a packed prefix when its value matches and the group is long
enough. It uses the displaced scalar schedule for the other inputs
when that schedule is available. The report lists the selected
values, and the cost includes the specialized and scalar bodies.

Once a helper has a packed mode, the planner can also keep a
variable shift in source order. It loads a cell, updates the carry
and stores the result before advancing. These extra choices come
from tests of the same input in either the helper or a direct
callee, including a single missing integer between two tested
values. Every choice must pass the loop checks. An ordered choice
counts toward code size. Only packed choices contribute estimated
vector savings. A short trip or any other value uses the original schedule.

A predicate or fixed-operand scan can also choose how to publish
each prefix using an invariant word. If both paths store one value
to the same span, the planner can combine their pure expressions
before the store. Each test remains conditional on its original
path. The fitted schedule selects the payload from the completed
prefix, sharing one shuffle network across the two paths.

## What a region can change

A complete tabulation counts as a single read when choosing
which calls to expose in a loop. Its initializer runs at build time.
Loops and calls in that initializer do not spend the caller's import
budget or trigger CPU-specific versions of a lookup. With a bounded key, the lane
expression reads from the shared array using its declared storage
width. The [package guide](packages.md) describes how the compiler
proves refusal outside the declared rows.

When a checked call splits a byte view into disjoint windows, the
[backing analysis](../Vive/Core/Optimize/Loops/Backing.lean) tracks which
side each result occupies. Subwindows inherit that side, so a chain of
`byte_split_mut` calls can lend several rows to one lane map. At a join
only the cuts shared by both inputs survive. A
[proof of the compiler query](../Vive/Core/Optimize/Loops/SplitHistoryProof.lean)
shows that a split instruction cannot see evidence from an earlier
visit to that same instruction. A successful call can therefore assign
both sides afresh. For a fitted loop that splits a wide word into
narrower fields, the planner can use this evidence to scatter the
fields into separate rows without testing each pair before the loop.

[Affine planning](../Vive/Core/Optimize/Loops/Affine/Projection.lean)
starts from the SSA bindings at the loop header. It uses the same
[invariant values](../Vive/Core/Optimize/Loops/Summary.lean) as recurrence
analysis. A mode or a sibling loop can reuse the set of scalar slots
written by a loop. For a selected path, the planner also tracks which
scalars are read before their first write. An instruction that reads
and replaces the same slot still needs its incoming value.

When the planner proposes interchanging or tiling a loop nest, the
`affineAssessments` entry from `vive loops FILE ROOT --json` describes
the same domain. A mode switch can make only one input value eligible. Check
`domain.fixedInputs` for the assumed slot values and the offer's
`guards` and `disposition` for when the schedule can run and whether
the planner selected it.

[Backing analysis](../Vive/Core/Optimize/Loops/Backing.lean)
reads the same indexed declaration as the effect checks. The planner
shares its result across pairs of views and consecutive candidates
that request the same slots in the same order.
Each candidate checks separation at its own entry. For a proposed change
of order, the [schedule](../Vive/Core/Optimize/Loops/Affine/Schedule.lean)
constructs an integer conflict system for each pair of accesses to the
same view that includes a write. The
[solver](../Vive/Core/Optimize/Loops/Affine/Solver.lean) must prove each
system empty. It first eliminates coordinates in source order. If that
fails, it starts again from the same integer inequalities and chooses
the coordinate with the fewest pairs of positive and negative
coefficients. A one-sided coordinate needs no combinations. If both
attempts fail, the report gives the first refusal. The renderer consumes
the plan without importing the elimination algorithm.

The [point checker](../Vive/Core/Optimize/Loops/Affine/Point.lean)
builds each stage’s instruction sequence once. It collects the changed
slots, then replays the sequence to check that every address has a
matching guard. It treats calls as opaque. Under that rule, the
[success footprint covers both exits](../Vive/Core/Optimize/Loops/Affine/PointFrame.lean).

For a dynamic split, the best scalar alternative may already express
each unresolved access as a complete cell at the loop counter. The
backend then clips the count to the shortest such view and retains
one counted loop with those same independence directives.
`Ordered.counterCell_bound` proves that every cell in that prefix fits.
The source header resumes at the first unprocessed iteration. In
[`split_views`](../tests/integration/typed_lanes/maps.vive), a short second
window still leaves the first write of the refusing iteration visible.

In [`lookup_scale`](../tests/integration/typed_lanes/maps.vive), a four-bit
key selects the last four bytes of an eight-byte record. Any key fits if
the table has 128 bytes. The loop report lists that extent and any output
that still needs an overlap check. Independent backing or an admitted
exclusive loan can settle overlap for the entire table. If a check fails,
the scalar loop reads each selected record in order and preserves all
writes before the first missing record.

In the same file, `lookup_cells` reads and writes four-byte cells.
Each index must be at most `word.max / 4`. The input key is at
most 255. The output index fits within the prefix where its
scaled address stays inside the view. The planner uses that
prefix to bound both direct operands and expressions built from
them. The [proof](../Vive/Core/Optimize/Loops/Lanes/TermBounds.lean)
names the physical addresses it assumes are representable.
An address with a reverse stride may wrap on purpose. Reaching a valid
cell that way cannot justify dropping a checked multiplication.
The compiler collects the tightest bound for each cursor when a
lane first needs one. Later terms share that table.
[`Body.upperBounds_eq`](../Vive/Core/Optimize/Loops/Lanes/Terms.lean)
shows that each term gets the same bound as scanning every fitted span.

The final lane can leave a pure binary word result for the scalar suffix.
If the packed emitter lacks the operation, [`Body.fitted_zero`](../Vive/Core/Optimize/Loops/Lanes/TermBounds.lean)
allows it to use a literal when the fitted upper bound is zero. For direct
floating arithmetic with equal strides, the packed group can publish this
zero along with its final result. The new groups replay nonfinite arithmetic
to preserve the scalar instruction’s choice of NaN payload. In
[`indexed_sum`](../tests/integration/typed_lanes/maps.vive), the high word of
the four-byte offset survives the loop. At index $2^{62}$ the low word wraps
to zero, so only the scalar loop can publish the correct high word of one.

A successful read at `n - 1` before an ascending traversal of
`0 .. n` establishes that `n` fits the view. [For example,
`fill_prefix`](../tests/integration/objects/packets.vive) reads the last
word before writing any others. The emitter compares the exclusive end
with the length and refuses if the end wraps to zero. This makes the
loop limit visible to the native compiler, even through copies. It
[computes the set of ascending limits](../Vive/Core/Native/Emitter.lean)
only when needed. [Both forms of the guard](../Vive/C/Objects/Loops.lean)
take the same edge for every 64-bit index and length.

A helper that returns a value no wider than 32 bits can pass that
bound back through another helper. The [width analysis](../Vive/Core/WordNarrow/Plan.lean)
checks both exits and each argument position separately. When two
arguments refer to one slot, both positions must preserve the bound.
A summary can use proofs from callees later in the checked graph.
The caller uses the wider representation when the proof stops at
a recursive edge, a foreign call or a call window.
[The nested tag example](../bench/optimizer/word-narrow/words.vive)
uses this rule for one of two results.

A 32-bit bitwise operation in a loop can keep a contributing Boolean
comparison in the same lane width. For unsigned `x < limit`, clipping
an invariant `limit` at `2^32−1` preserves the comparison when the
upper bound on `x` is strictly below that endpoint. For `limit < x`
the endpoint itself is a valid value of `x`. The C compiler can compute
the saturation mask once before entering the loop. The independent
[renderer proof](../../proofs/lean/ViveProofs/Renderer/Words/Narrow.lean)
uses only the interval bound and strictness to establish the result.

For example, write `low < x && x < high` in a loop that accumulates
bits. On the speed path, the compiler can evaluate both comparisons
and combine their results as one mask. Every operand must be a word
already available at the first test. Calls, loads and checks that can
refuse still short-circuit. A common suffix belongs to at most one
combined expression, even if many other branches lead to it.

[The execution proof](../Vive/Core/BooleanMaskBounds.lean) relates the
mask to the original branches when the comparisons agree on the path
taken. The C reader cannot yet certify a compound mask in one step.
To check the scalar export, run
`vive coverage FILE ENTRY --without loop-lowering`. The size profile
also keeps the original branches.

The [word bounds table](../Vive/Core/StoredWord/Frame/Model.lean)
shares unchanged slot ranges between instructions. When a word
changes, the solver copies the path to one small block. If the
[transfer](../Vive/Core/StoredWord/Transfer.lean) learns a bound for
that slot, it writes the new bound directly. Other written slots
lose their bounds. A sole forward predecessor replaces its earlier
contribution. At a join the solver skips equal ranges, including
shared arrays of bounds.
The [merge proof](../Vive/Core/StoredWord/Frame.lean) shows that
a slot keeps a bound only if both incoming paths supply one.
Operations that can refuse contribute both exits.

On a backward edge the solver widens a known upper bound only if
it grows. For example, `base = x & 65532` stays at most 65,532
throughout a loop. Adding `i & 3` still fits in an unsigned 16-bit
field. Widening the unchanged bound to 65,535 would lose this fact.
For a growing cursor incremented by one, the solver can skip intermediate
bounds up to the strict loop limit or an earlier literal comparison.
For example, a body that requires `i < 3` before incrementing `i`
can still prove that `i + 252` fits in a byte after the loop when
`i` starts at zero.
The [checker](../Vive/Core/StoredWordPlan.lean) checks the computed
table against every feasible edge using ordinary joins.
The [soundness proof](../Vive/Core/StoredWordBounds.lean) covers
ordinary steps, task outcomes, refusal on call entry and both
returns from a call.

A word that stays fixed across a lane group can retain its checked
upper bound at the loop header. The planner applies these bounds before
choosing a width for each branch. In `subtract_broadcast`, for example,
a 32-bit field read before the loop fits the same lane as a field read
inside it. In [`xor_bytes`](../tests/integration/typed_lanes/maps.vive),
masking the key once before the loop suffices to prove that every
result fits in a byte. A helper can use the key if its call contract
preserves that input. In `xor_indexes`, the key is the advancing
cursor, so the store keeps its range check. The
[omitted-test proof](../Vive/Core/Optimize/Loops/Lanes/Bounds.lean)
uses the typed header frame and the program's input-retention facts.

The grouped prefix excludes the loop limit. `Plan.grouped_test` proves
that adding one to the loop counter cannot overflow in this prefix.
The proof covers a check on the sum and a check that the counter is
at most 2⁶⁴−2 before the increment. The [C path reader](../Vive/C/Views/Lanes/Path.lean)
recognizes the latter after the byte load in a grouped scan.
An inclusive loop runs its last iteration with the ordinary checks.
For an ordered copy, the [transfer planner](../Vive/Core/Optimize/Loops/Lanes/Transfer.lean)
also recognizes a bound on a cursor before adding a literal offset.
[`copy_checked`](../tests/integration/ordered_loops/transfers.vive) checks
both origins and the increment. In both C profiles,
[`renderedViews`](checked-declarations.md#check-proof-coverage) proves
this copy. Within the fitted span, neither an address sum nor the
cursor increment can wrap. The proof accepts either operand order
and checks the same branches as the scalar loop. When the destination
overlaps a later source byte, subsequent reads see the earlier writes.
Folding a conditional assignment can leave an unreachable jump in the
ordered loop. The [ordinal check](../Vive/Core/Native/ViewC/Ordinal/Flow.lean)
requires facts at the loop entry and every in-loop successor of a row
with facts. The [path proof](../../proofs/lean/ViveProofs/Renderer/Views/Ordinal/Path.lean)
shows that this covers every step inside the guarded loop.
For an unconditional single-byte map with literal operands, the C worker
stages fixed groups. GCC at `-O2` can then vectorize a transformation such
as `(src[i] + 7) & 255` even when the full prefix length is unknown.
In the [byte predicate examples](../bench/optimizer/byte-predicate-run/check.py),
`prefix` returns the cursor and last byte. Its checked `i++` tests the
counter before updating it. Both C profiles cover this loop. `mark`
increments an independent counter. If that increment overflows, the
loop refuses and keeps the bytes it already wrote.

The interpreter sign-extends the low field before an arithmetic right
shift. [`WordWidth.signedShift_bits`](../Vive/Core/IR/Word/ShiftProof.lean)
relates the shift to signed division by a power of two with rounding
toward negative infinity. `WordWidth.signedShift_field` shows that
shifting a field up to the sign bit and back sign-extends the field.

A [signed lane](../Vive/Core/Native/LoopLanes/Operands.lean) can keep the low
32 bits of a sign-extended word. The generated C narrows it on assignment
and restores the sign on a full-word read. The [width analysis](../Vive/Core/Optimize/Loops/Lanes/Widths.lean)
uses each term’s unsigned bound to compute its signed range. It traces
[tests, reductions, register outputs and stores](../Vive/Core/Optimize/Loops/Lanes/Terms.lean)
back to their operands. A store of at most four bytes needs only the low
32 bits. Another use of the same value may still need all 64 bits.

An 8- or 16-bit arithmetic right shift reads the low bits of a signed
32-bit lane directly. The helper masks the count. The caller promotes
the signed result through `int32_t` to a full word, so a later store
or comparison receives the sign-extended value.

When helpers convert 64-bit integers to binary32, the planner extends
the bounds through each new term. With unchanged input limits,
[`Body.upperWith_append`](../Vive/Core/Optimize/Loops/Lanes/TermBounds.lean)
proves that resuming the unsigned pass gives the same bounds as a fresh pass.
[`Body.wordRanges_append`](../Vive/Core/Optimize/Loops/Lanes/WidthProof.lean)
proves the same for signed ranges under the default input limits.

To size a comparison and its selected result, the emitter carries bounds
of fixed words through the lane expressions. In `shift_fields`, one loop reads a
32-bit bias before entry and XORs it with each 32-bit cell. The comparison
of the result with the cell can use 32-bit operands. A second loop reads a
64-bit bias, so its comparison includes the high bits. The
[`operands_bounded` proof](../Vive/Core/Optimize/Loops/Lanes/Bounds.lean)
uses the bounds at the respective headers.
It excludes cursors, reductions and other slots written back by the group.

In `sum_u32le`, two unsigned 32-bit inputs add to at most
`2 * (2^32 - 1)`. The 64-bit sum is therefore at least as large as
either operand. The planner can omit the overflow test inside the
fitted prefix. It checks the bounds of the two operands before adding
them. A bound on the wrapped result alone cannot justify this step.
With full-width inputs, `sum_u64le` keeps the check and preserves earlier
writes on overflow.

For an integer map with independent table reads, the prefix covers
a whole number of groups. It uses the original table base and
word-sized offsets. With a full word per output and no repeated
samples, Clang sees one stream of independent iterations. This lets
it gather and store several words at a time. Narrow stores can share
a group, as can inputs that repeat across several iterations. The
native compiler chooses the instructions and vector width. A tail
runs through the original checked loop.

A short row may contain zero complete groups. When only the counted
loop accesses the data, the C emitter lets the loop condition handle
zero and advances the cursors by the rounded count. A group that
captures inputs, publishes results after the loop or needs an
additional execution guard keeps the outer test.

For example, [`lookup_cells`](../tests/integration/typed_lanes/maps.vive)
writes `dst[i] = table[key]` using a `bytes<u32le>` table. The layout
sets the width and byte order. The table's shared access permission and
the range of the byte key let the planner check the whole table before
the loop. A short table still uses checked reads in source order.

The same plan handles borrowed or owned tables of unsigned integers. In
[`lookup_slice`](../tests/integration/typed_lanes/maps.vive), a byte key
indexes a `u32[]`. The bound is 256 **elements**. For a fixed array the
compiler can check that bound directly. A slice or buffer uses its live
length. If the table might overlap a write, the plan checks for overlap
before the first group. On failure it runs the original loop, preserving
earlier writes and the first refusal. The checked
[`Inputs.cell_trace`](../Vive/Core/Optimize/Loops/Lanes/TermBounds.lean)
relates one successful lookup to borrowing the cell, reading its value
and ending the loan.

A loop can also call a [computed table](packages.md#tabulate-an-indexed-value)
with an unsigned key and result. If the compiled unit has the rows and the
key always fits, each lane reads that immutable array directly. For example,
`(x & 31) + 3` fits in a table of 35 rows. With 33 rows the procedure
may still accept key 33 and refuse key 34. Its original body determines
what happens on a miss. The planner extends the bounds it already has
when another table call adds terms. The [bounds proofs](../Vive/Core/Optimize/Loops/Lanes/TermBounds.lean)
show that resuming from an unchanged prefix gives the same bounds, and
that a bounded lookup returns the supplied row. The [package tests](../tests/integration/packages/native_tables.py)
exercise a table edit and the writes before a refusal.

If a helper adds two samples, the map can call it with the same
sample twice. Call admission checks that both parameters preserve
the value. Each imported byte view still needs its own slot.

A lane plan shares its [clipped bounds and remaining tests](../Vive/Core/Optimize/Loops/Lanes/Transfer.lean)
between entry fitting and native emission. Each unresolved test must pass before
the group commits. In
[`sum_u64le`](../tests/integration/typed_lanes/maps.vive), all three
cell indices fit the current group, but adding two words can still
overflow. The group checks the sum. If it overflows, the original
loop resumes and writes only the values before the failing addition.
[`Plan.omitted_test`](../Vive/Core/Optimize/Loops/Lanes/Bounds.lean)
proves that each omitted predicate holds inside the fitted ranges.

A loop such as [`flag_cells`](../tests/integration/typed_lanes/maps.vive)
updates nonoverlapping fields in one view. For a field at `i * stride`,
the complete prefix includes the last record as soon as its field fits.
Trailing padding is optional. If the checked offset and the first read
can both lead to the same immediate refusal, and the only intervening
assignment writes a local offset, both optimization profiles can go
directly to that refusal after the full prefix. A visible offset
assignment or a handler keeps the original path.

[`field_capacity` and `clipped_refuses`](../Vive/Core/Optimize/Loops/Lanes/Bounds.lean)
prove that this count is exact and at most the view's byte length.
If the offset fits a word, the next primitive read refuses without
changing slots or memory. Matching the instruction path and emitting the
prefix remain trusted.

The [active counter](../Vive/Core/Optimize/Loops/Lanes/Bounds.lean)
is strictly below the trip limit throughout that prefix. In
`tint_through`, the limit is at most 16, so `i << 4` fits in a
byte at every position in the prefix. The source also visits the
limit itself. If the limit is 16, that last store refuses and
the preceding edits remain visible.

The [packed map emitter](../Vive/Core/Native/PackedLanes.lean) writes
64-bit results in ascending address order when every packed group completes
directly. The C compiler combines adjacent stores at its preferred width.
Groups with a replay branch use a single aggregate copy for each result.

An optional input does not always need a length test on every iteration.
In [`present_payload`](../tests/integration/typed_lanes/maps.vive), the
loop reads `extra[i]` only when `extra.len` is nonzero. Each successful
[span check](../Vive/Core/Optimize/Loops/Lanes/AccessProof.lean)
also proves that the input is nonempty. The grouped loop can omit the
test while the descriptor is unchanged. For an empty input the original
loop runs from the start. For a short input it resumes after the last
complete group, preserving earlier output.

The same proof handles `if at == src.len then 0 else src.u16le[@at]`.
When a complete field fits, its start is strictly before the endpoint.
The original branch handles an exact end and a short final field.
Both the address and the view must match. A shifted read from the
output keeps the ordered traversal.

If an existing entry check covers every access, the
[planner](../Vive/Core/Optimize/Loops/Plan.lean) keeps the original loop
unless grouping also exposes a selection, reduction, helper or bulk transfer.

For a loop that repeatedly combines bits with AND or OR, Core can
compute a partial result as narrow as its inputs. It combines the
partial with the full initial word after a nonempty group. An empty
loop keeps that word. If each iteration sets at most one bit at a
distinct position, OR packs the flags and AND gives zero after two
iterations. The [fold proofs](../Vive/Core/Optimize/Loops/Lanes/WordProof.lean)
cover the initial word, partial width and distinct positions.

[Packing eight flags](../tests/integration/typed_lanes/maps.vive)
needs eight inputs even when the ordinary batch would read more. The
planner caps its batch estimate at the mask width. The worker packs
only a complete mask starting at bit zero. If the loop starts later
or the input ends early, the ordered loop handles those bits.

For a complete mask spanning two or four 16-byte vectors, the
[native runtime](../runtime/vive_words.h) can sum adjacent pairs of
weighted bytes when the C compiler exposes that vector operation.
Three rounds leave one byte per eight flags. Smaller masks use the
compiler's Boolean vector conversion or pack eight flags at a time.
Both preserve the bit order of the scalar loop. Define `VV_LANES_PORTABLE` for a
[comparison without vector extensions](../tests/integration/typed_lanes/words.py).

[The mixed reduction](../tests/integration/typed_lanes/maps.vive)
also records the smallest and largest unsigned values. The planner
recognizes `min`, `max` and equivalent comparisons in either
operand order. For a group of unsigned 16-bit values, the local
minimum starts at 65,535 and the maximum at zero. The loop
combines each completed partial with the full initial word. An
empty input keeps that word, even if it is larger than 65,535.
A refused access preserves the contributions of earlier elements.

If the loop computes just one extremum and its accesses are already
covered, the planner keeps the scalar loop when it can use the
same width. The [lane evaluator](../Vive/Core/Optimize/Loops/Lanes/Evaluation.lean)
models the selected value and prepares the field writes.
The [selection proof](../Vive/Core/Optimize/Loops/Lanes/Proof.lean)
covers comparison order and ties. The [fold proof](../Vive/Core/Optimize/Loops/Lanes/WordProof.lean)
accounts for the initial value.
Floating-point and signed comparisons have different ordering rules.

For a plain AND or OR of loaded fields, a single check can already
cover the entire loop. The planner keeps that check unless adjacent
fields can use an accumulator narrower than the 32-bit C arithmetic
type. If every access is already proved, a new loop must also save work.
It can narrow a group of adjacent fields whose partial fits in one
field. It keeps the original loop for full words and for fields that
need padding or a gather. The planner and emitter use the same width. See
[`collect_bits`](../tests/integration/typed_lanes/maps.vive).

A [lane map](../Vive/Core/Optimize/Loops/Lanes/Traversal.lean) can select a
different input stream according to a condition that is fixed for the
whole loop. For example, in a byte map with `if mode < 7 then value ^=
extra[i]`, one arm needs the extra view and the other can process an
empty extra view. The planner follows the two complete paths separately.
It requires the compared frame words to be live on entry and preserved
on both backedges. It considers a pair of integer maps when one arm
saves a payload read or a check, and charges for both bodies.
The [native code](../Vive/Core/Native/LoopLanes.lean) tests the original
condition once, then fits only the selected map's streams. The scalar
header resumes at the first unprocessed lane, including on a short view.

A nominal unsigned 64-bit counter can use the same lane map as a word.
The planner reads the integer comparison, its private flags and the branch
together. It checks the unit increment and includes checked additions in
the lap's overflow tests. In
[`copy_nominal`](../tests/integration/loop_qualification/overlap.vive)
the source and destination can overlap. The transfer reads earlier writes
in order and replays the last fitted lap, so the final byte and any partial
writes before refusal remain visible. Run
`./dev check loops --test core/tests/integration/loop_qualification/overlap.py`.

In [`selected_inputs`](../tests/integration/typed_lanes/maps.vive), each
of two independent conditions chooses the view for a load. The two arms
agree on the cell, index, result and continuation. The planner binds each
selected address and length on entry and fits one integer map. An unused
input may be empty. For a rectangle of rows, the selected views can have
independent pitches when their storage is disjoint. A shared pitch lets
the planner test the first row for identical cells or disjoint windows.
[Span.sameStride_pointwise](../Vive/Core/Optimize/Loops/Lanes/SpanProof.lean)
shows that matching first addresses and contiguous strides give matching
cells at every step, even across views.
Shifting the output into a later input cell preserves the ordered path,
where each read can see the preceding store.

When a loop writes separate columns in one view, the planner compares
their offsets. In [`square_planes`](../tests/integration/typed_lanes/maps.vive),
each cell occupies four bytes and the second column starts 128 bytes
after the first. Up to 32 consecutive cells fit without overlap. The
planner can use a known loop bound or test the length of the fitted
prefix. It clips both columns at the farther endpoint because they
share a cursor and stride. On a longer run an earlier write can supply
a later read, so the loop keeps the original order.
[`Span.plane_separation`](../Vive/Core/Optimize/Loops/Lanes/SpanProof.lean)
covers this distance rule. For integer maps that split wide cells, the
planner gives the vectorizer an independence hint only after proving
all the input and output pairs independent across iterations.

[An affine loop reading a borrowed owner](../tests/integration/loop_affine/kernels.vive)
uses the same descriptor for its extent check and its reads.
If an input or destination is shorter than requested, the ordinary
loop commits the valid prefix before it refuses.

In [`converted_rows`](../tests/integration/typed_lanes/maps.vive),
each row starts by reading a key. The planner can prove that the matrix
fits without reading any keys. The key load stays in its original place,
so a missing key leaves just the preceding rows committed. When the
only floating operation converts an unsigned word of at most 32 bits to
binary32, complete groups can use packed conversion under the usual
floating-point controls. A partial group keeps the clipped row traversal.

In [`finite_words`](../tests/integration/typed_lanes/maps.vive),
converting an unsigned 32-bit integer to binary32 can round up to
\(2^{32}\). Even that largest result is finite and nonnegative. Its
raw bits are at most `0x4f800000`, so a later word comparison with
the encoding of infinity always gives the same answer in every lane.
The compiler can keep just the selected value. A comparison with
`0x4f800000` for equality still depends on the input. The conversion
itself can raise an inexact flag, even if its bits are discarded.

The [conversion bound](../Vive/IEEE/TruncationBounds.lean) covers
unsigned 32- and 64-bit inputs and both IEEE formats.
[`Plan.decideTest_sound`](../Vive/Core/Optimize/Loops/Lanes/WidthProof.lean)
justifies using one result when the operand ranges decide a word
comparison. The [native emitter](../Vive/Core/Native/PackedLanes.lean)
is responsible for preserving the floating-point effects.

In [`selected_sum`](../tests/integration/typed_lanes/maps.vive), the
chosen input feeds binary floating-point arithmetic. Its result is
normalized before the store. The planner follows the possible source
of each arithmetic NaN payload through the direct binary chain, and
requires the stores and live frame values to be independent of the
payload. A threshold below the masked quiet bits selects the same
replacement for every NaN. The packed operation and its scalar replay
use the same selected descriptor.
[Quiet-mask proof](../Vive/Core/Optimize/Loops/Lanes/FrontierProof.lean)

For signed input bits, write `f32(i32.from_bits(raw))` to round the
signed integer once. This operation is total, even for the most negative
integer and when another output is already live.
For a 64-bit input, rounding first to binary64 can change the binary32
result. With AVX-512DQ the [runtime](../runtime/ieee_lanes.h) converts
the group directly. On other vector targets, if every magnitude fits
in 32 bits, it rounds the magnitudes together and restores their
signs. For larger values it converts each signed or unsigned integer
directly to binary32. [Boundary cases](../tests/integration/typed_lanes/map_arithmetic.py)

For an unsigned 16-bit value, `min(x ((0 -% x) & 65535))` computes
the magnitude of the signed interpretation. The native loop uses this
identity for 8, 16 and 32 bits when the bound on `x` fits the mask.
It subtracts the carrier size in 64 bits when the sign bit is set, so
the conversion to the signed type is in range. Widening before negation
preserves the magnitude 32768 at the 16-bit signed endpoint. For a
wider input the minimum can differ, as with 257 and an 8-bit mask,
where the result is 255. See `carrier_magnitude` in
[`TermBounds.lean`](../Vive/Core/Optimize/Loops/Lanes/TermBounds.lean) and
[`magnitude16`](../tests/integration/typed_lanes/maps.vive).

The conversion `f32(i32.from_bits(bits))` uses a signed 32-bit lane.
The planner also recognizes a program that rounds the unsigned
magnitude and then restores the sign. Both programs have the same
inexact flag because rounding depends on the magnitude. If another
expression uses the positive intermediate, the planner clears the
sign bit of the signed result for that use. For a loaded 32-bit cell,
the original read supplies the floating control dependency through its
captured base pointer. Computed inputs retain their value dependency.
Direct packed maps copy the low half of a group and then the high
half. This exposes the write order without extracting each cell.
The C compiler chooses the store width, including for unaligned outputs.
See `signed_cast` and `positive_cast` in
[`WidthProof.lean`](../Vive/Core/Optimize/Loops/Lanes/WidthProof.lean)
and [`signed_pair`](../tests/integration/typed_lanes/maps.vive).

Shifting an unsigned word right and then left by the same literal
distance clears its low bits. The planner uses a mask so the C
compiler can see which bits of the preceding expression survive.
[`clearLowBits`](../Vive/Core/Optimize/Loops/Lanes/WordProof.lean)
proves the identity for every word and distance.

A 64-bit input to `f32` can use a 32-bit conversion if the range proof
shows that both conversions see exactly the same integer. For example,
arithmetic right shift after a matching left shift can sign-extend a
16-bit field. The compiler preserves the sign even when the field is
negative. With ambient rounding it preserves the caller’s rounding
mode and exception flags. See [the worked loop](../tests/integration/ambient_f32/wide.vive)
and `integer32_operand` in [the proof](../Vive/Core/Optimize/Loops/Lanes/WidthProof.lean).

A contiguous conversion with one output can use fixed-size groups
when the iterations are independent. The host compiler chooses whether
to vectorize each group. The remaining elements use the scalar loop.

When a branch either keeps a value or flips a fixed set of bits, each
lane chooses an XOR mask. For example, restoring a sign after rounding
an unsigned magnitude flips only the sign bit. Two masks that agree at
every possible set bit preserve the entire magnitude. The compiler uses
the [word bound and recovery proof](../Vive/Core/SSA/WordFacts/Meaning.lean)
to recognize that storing the result observes the rounded value.

A checked floating-to-integer conversion rejects infinities and NaNs.
When it reads a live arithmetic result at the same precision, its range
test also covers the result's nonfinite replay condition. If the last
test in a group checks such a conversion, the compiler moves the
cast and its uses after the test. Earlier casts use a safe input on
failing lanes so that a later test can read the result.
[Frontier coverage proof](../Vive/Core/Optimize/Loops/Lanes/FrontierProof.lean)

A word map can reuse a masked field across two thresholds. For example,
flushing a subnormal clears bits only below the smallest normal magnitude.
A subsequent NaN test on the same magnitude can use the original mask.
The [word inequality](../Vive/Core/Optimize/Loops/Lanes/FrontierProof.lean)
covers any bit clearing below the lower cutoff. Other uses still see
the filtered value, including comparisons below that cutoff.
[`threshold_mask`](../tests/integration/typed_lanes/maps.vive)

A low-bit mask can also narrow the arithmetic leading to it. In
`(x +% bias) & 255`, adding the low 32 bits of each operand gives
the same output byte even if the full sum wraps. The
[renderer](../Vive/Core/Native/SignedLanes.lean) follows single-use
operations up to the mask. A wide intermediate shared inside
the loop keeps the entire chain at its original width. A right shift needs a
separate range proof because it can move high bits into the result.
The [word identities](../Vive/Core/LowWordBounds.lean) justify truncating
modular arithmetic. The [bitwise width rule](../Vive/Core/LowWord/Bitwise.lean)
requires one operand to fit for AND, and both operands for OR and XOR.
Overflow tests still observe the original words.

For a typed `u32` counter, `i +%= 1` already defines which bits
survive. The [C emitter](../Vive/Core/Native/Integer.lean) evaluates
wrapping sums, differences and products in an unsigned type at least
as wide as the result and as C's `int`. This lets the native compiler
vectorize a counter that crosses zero and keeps a `u16` product from
overflowing a signed `int`. [The proof](../../proofs/lean/ViveProofs/Renderer/Plain/Operations.lean)
covers conversion back to a signed or unsigned result.

Some maps store a narrow field and keep the last full value. For
example, [`retain_full`](../tests/integration/typed_lanes/maps.vive)
writes the low byte but returns the whole sum. A direct integer map can
leave its last complete iteration to the scalar loop. Earlier iterations
then need only the bits they store.

For independent strided maps of 1-, 2-, 4- or 8-byte fields, the emitter
can keep the full prefix in the loop. It computes the final wide values
before the first store, then publishes them after the prefix. This also
works in place when a store affects only its own iteration. In
[`retain_shifted`](../tests/integration/typed_lanes/maps.vive), shifting
the destination forward by one field lets each write change the next
read, so the scalar loop handles that overlap. Both paths restore the
last successful value before a short read or write refuses.

For a map that writes directly to fields of one width, the
[operand renderer](../Vive/Core/Native/LoopLanes/Bindings.lean) works back from
full-width expressions. Suppose a rounding operation adds one
bit from a 32-bit field to another 32-bit value. Keeping the masked
bit in a 32-bit temporary avoids packing bytes and widening them
again. The width propagates through masks, shifts and choices already
computed in 32 bits. A wide destination alone does not force narrow
arithmetic or comparisons into wider lanes. The checked values and
the order of writes stay the same.

In the JSON report, `facts.effects.during` includes everything observed
during an iteration, including a callback followed by a fault.
`facts.effects.continuing` tells you what the next iteration can reuse.
If a helper shrinks a buffer only on refusal and refusal exits the loop,
the successful continuation still has its original length. If refusal
rejoins the loop, the next access needs a new bound. The first ordering
`barrier` identifies the operation that constrains motion. A call that
might never return can be a barrier even when its footprint is empty.
[Region effects](../Vive/Core/Optimize/Loops/Effects.lean) ·
[Host projections](../Vive/HostView/ABI.lean)

In Lean, [build the effect plan](../Vive/Core/Optimize/EffectSummary.lean)
once for the checked graph. Its lazy `effects.procedures` index keeps the
first declaration of each name. The [planner](../Vive/Core/Optimize/Pipeline.lean)
shares that index across input propagation, word bounds, table scans and
owner initialization. Pass the effect plan to `Loops.Definitions.build p effects info`
and reuse `defs.facts` across the regions in `info`. A pass that reads
[call effects](../Vive/Core/Optimize/EffectPlan.lean) can import
`Vive.Core.Optimize.EffectPlan` without loading the analyses that infer
[published summaries](../Vive/Core/Optimize/CallSummary.lean).
`effects.protocolUsers` returns the set of workers that might observe a
protocol. The [caller search](../Vive/Core/CallTargets.lean) and the
arena and interleaving certificates also use sets. Test membership
with `.contains name`. The [closure law](../Vive/Core/Dependents/Closure.lean)
relates that membership to the ordered walk over the same edges.
Use `EffectPlan.standalone p` only when examining a procedure in isolation.
It has no contracts for other workers.

- In the [direct RGB converter](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/swscale/direct_rgb.vive), a helper writes individual fields of a pixel. The [lane planner](../Vive/Core/Optimize/Loops/Lanes/Body.lean) projects the stores into caller coordinates, checks the complete [window](../Vive/Core/Optimize/Loops/Lanes/Access.lean), and uses the stride to establish independent writes. Subsampled reads such as `u[x / 2]` reuse a chroma sample across a pair of pixels. The [access proof](../Vive/Core/Optimize/Loops/Lanes/AccessProof.lean) covers clipped groups under the planned descriptor and cursor assumptions. Clang selects the machine vector width.
- In [`paired_mask`](../tests/integration/typed_lanes/words.vive), a single byte view holds an interleaved source, a contiguous mask and the output. When each iteration reads the first of two little-endian 16- or 32-bit fields, the lane plan can read the pair and retain its low field. This plan has two input streams. Wider loads can shorten the native vectors for additional contiguous inputs. The report shows the wider read. The grouped prefix stops before a short pair or an overlapping output. The original loop can still read an unpaired final field and preserves writes up to the first refusal.
- For a copy between independent ranges, a loop can load a pair of 16- or 32-bit little-endian fields. It can also store a pair of 16-bit fields by preserving the upper half. Reading and writing a full 64-bit destination word to keep its upper half made several copies slower, so the planner leaves those stores at their original width. A short last pair resumes in the scalar loop. A backwards copy starts at the wrapped byte address and clips the prefix before crossing byte zero. When both ranges descend, the prefix is a single contiguous copy starting at its lowest addresses. The original loop runs the last lap to reconstruct its scalar results. For opposite directions the loop copies one cell at a time and keeps its normal scalar writebacks. [Fixtures](../tests/integration/typed_lanes/words.vive) · [Bounds](../Vive/Core/Optimize/Loops/Lanes/AccessProof.lean)
- A [record exchange](../Vive/Core/Optimize/RecordFields/Exchange.lean) tracks the new and displaced values. A field already holding the same SSA value needs no transfer. Calls, writes and joins can invalidate that fact.
- An authored `region_expr` permits contraction within its expression. [Arithmetic planning](../Vive/Core/Optimize/ArithmeticRegion/Plan.lean) checks the caller's control flow, windows and conversion domains. An [`ordered` recurrence](../Vive/Core/Optimize/ArithmeticRegion/Ordered.lean) constrains the loop that carries the dependency. [Square-root analysis](../Vive/Core/SSA/FloatFacts.lean) can justify a constrained IEEE operation on sums of squares. Unknown inputs keep library domain-error handling.

The planner records each instruction’s data operation and preflight checks
together. It checks sample widths statically because the preflight runs
before samples are read. For example, an unsigned sample must fit in 31 bits
to serve as a signed 32-bit operand. The preflight can test an integer index
against that same signed domain at runtime.

Use `samples.u32le[i]?` to read cell `i` in an arithmetic region.
The region checks the index against `UINT64_MAX / 4` before running
the data loop. The [bound proof](../Vive/Core/Optimize/ArithmeticRegion/Window.lean)
covers any positive cell width. On overflow the original worker runs
from entry, preserving earlier writes and the source refusal.
The same preflight can cover an explicit high-word test. The
[reduction proof](../../proofs/lean/ViveProofs/Arithmetic/Ambient/Region/Walk.lean)
follows either form. In the ordered fallback, the
[C reader](../Vive/Core/Native/ViewC/Iteration/Reload.lean) checks
that a fitted byte span covers the product before accepting an
omitted index test or a constant high word of zero. The [energy examples](../tests/integration/ambient_region/energy.vive)
exercise single reductions, matrix rows and an ordered fold.

## Which schedules share an implementation

The [loop policy](../Vive/Core/Optimize/Loops/Policy.lean) lists the offer kinds used in reports and saved profiles. The [recipe definitions](../Vive/Core/Optimize/Loops/Implementation.lean) map each schedule to its `kind`.

In workers with scalar locals, a fixed outer loop can repeat an inner
loop bounded by a parameter. Its C comparison can expose 1 and 2
as constants when the parameter equals either value. This leaves the
original body and its refusal edges in place. The
[comparison proof](../../proofs/lean/ViveProofs/Renderer/Words/Step.lean)
establishes equivalence for every pair of word operands.

| Report names | Why the alternatives differ |
| --- | --- |
| `counted` | Copy a [successful lap](../Vive/Core/Optimize/Loops/Lap.lean) with its failure edges. [Fitted accesses](../Vive/Core/Optimize/CountedAccess/Plan.lean) require a unit advance and stable limit. |
| `ordered` | An [ordered copy](../Vive/Core/Optimize/Loops/Ordered.lean) can move invariant work or replace a whole transfer. Each copy checks its span on every external entry before omitting the corresponding checks. |
| `predicate`, `byteRun`, `equalFields` | [Scan a prefix](../Vive/Core/Optimize/ByteScan.lean) while preserving the rejection edge and cursor position. Paired-field equality also reads a second view. |
| `copy`, `move`, `repeatStore` | Preserve a bounded copy's partial prefix, prove the direction of an overlapping move, or prove a repeated value fits its layout. |
| `lanes`, `channels`, `finiteFma` | Group independent operations, carry state between samples of each channel, or use a guarded FMA worker. |
| `version`, `affine` | [Clone under stronger bounds](../Vive/Core/Optimize/Versions/Plan.lean) or reorder a nest after checking its dependencies. |
| `counterCycle`, `countShifts`, `linearFold`, `record` | Summarize a counter exit, shift count, linear byte transition, or words observable on record validation and refusal. |

An inclusive loop over packed views can use the same `ordered` offer. The
[paired read example](../bench/optimizer/strip-loops/README.md) exposes its
completed sum and the last field read on either exit. The guard checks the
number of complete laps and their actual byte extents. The inclusive limit
can fall between two field starts. If the guard fails, the original loop
can still complete some laps before a read refuses.

For a bounded byte copy, the speed profile stops the transfer at the first
limit or view boundary. Raw bytes and typed octets share this ordered
transfer. With a single cursor and a `cursor < limit` header, a
prefix of at least two bytes selects the fast path. Independent cursors
and equality exits keep the quoted trip count. This lets the C compiler
omit the bulk path for a short tail after a wider copy.
For typed octets the transfer reads at the cursor and can
add a destination offset. Wider typed fields and extra scalar
assignments keep their checked schedules.
Overlapping writes can supply later reads. The
[ordered transfer](../runtime/vive_views.h) repeats the starting bytes in
that case. If the last store advances both cursors to their limits, the
write test selects the exit. At a short view the scalar body executes the
original failing read or write. The [tests with protected memory pages](../bench/byte-ranges/README.md)
compare the live words and every byte written.

A literal limit alone leaves the original body and its failure edges in
place. When the only proposed change is to carry linear recurrences for
at most two known visits, the native compiler sees the original arithmetic
and can fold the two values.

Remove `history` rows named `short`, `structured`, `span` or `strip` from saved profiles.
The [profile reader](../Vive/Compiler/LoopProfile.lean) rejects these
names. Scalar code needs no history. For an old `strip` or `span` site, collect fresh
counts for `ordered` because its guard admits different inputs. If a snapshot
embeds the old profile, set `VIVE_LOOP_PROFILE` to the revised file when
reading the snapshot.

In [`byte_move`](../std/byte_ranges.vive), the direction of each loop
matches the order of the two starting offsets. When every entry shows
that order, the planner credits the `move` offer with the whole scalar
lap. It can also compare starts when both end cursors add the count.
The emitted guard still checks the direction and both ranges before
`memmove`. An unknown direction leaves the cost of `move` unchanged.
The `ordered` offer can also handle a loop that reads its earlier writes.

The successful path of a counted lap ends at the first latch.
The [path proof](../Vive/Core/Optimize/Elision/SpineProof.lean) gives each
instruction on that path a unique position. The guarded bound therefore
applies to any such checked path without repeating the planner's search.
One forward pass records the stride and the offset at each position.
The planner reuses the index cursor for the unit step and for each
field or window addressed by that index.

The [cursor proof](../Vive/Core/Optimize/Loops/LapProof.lean) uses
`Advance.atEdge` to describe every outcome leading to the next site
on a copied lap. A refused byte load leaves its destination unchanged.
If success reaches the same site, the destination may hold the loaded
byte, so the planner cannot count on it staying unchanged.

The [finite FMA planner](../Vive/Core/Optimize/FiniteFma.lean)
decodes each shared eight-lane helper once. The first matching call
sets the caller's two input views and loop bound. Only calls with
those same inputs and bound can use the specialization, and only if
the corresponding worker keeps its finite variant. The
[protected-buffer comparison](../bench/optimizer/finite-fma/README.md)
exercises the optimized and fallback paths.

For a packed-byte map, the [identity arm](../Vive/Core/Optimize/Loops/Elements/Plan.lean)
bypasses the mapper when the input and output have equal widths and the
mapper preserves the sample. An arm can require a zero context or disjoint
windows. A map from `u16le` to `u16be` still changes byte order on this
arm. A map from `u8` to `u16be` uses the ordinary element conversion.

A [carried exchange](../Vive/Core/Optimize/ExchangeRuns.lean) moves one value through
consecutive initialized cells of a buffer or fixed array. Each exchange puts the
carried value into one cell and picks up its resident. The matcher proves that
the successful path increments the cursor by one and returns to the same test
with an independent limit. For a complete nonempty interval, the worker
checks the range once. For a fixed array it takes the address of the declared
member at the starting index, as in [`selected_shift`](../tests/integration/objects/storage.vive).
It exchanges the first resident with the carrier directly
for a singleton. Its short loop forwards each displaced resident to the
next cell, then publishes the tail to the carrier. Each following exchange
charges at least one address-sized register against the common 64-byte
copy budget, or the resident's storage width if larger. Longer runs move
the intervening cells with `memmove`. The incoming value goes at the start
and the cursor reaches the limit. The Reference history theorem gives
the final frame for arbitrary residents, including owners. Empty intervals
exit at the comparison. Incomplete intervals follow the original exchanges
through the first refusal. [Standalone permutations](../bench/vector-shifts/loops.vive)
observe the carrier and cursor after the loop.
[Reserved insertion](../std/owned_vector.vive) puts the carrier into a spare slot.

### Checking a whole range at loop entry

A `counted` loop can check the last address once and keep the original
iteration order. For example, [this scatter](../tests/integration/ordered_loops/transfers.vive)
writes two bytes at `i * pitch`. For a nonempty loop ending just before
`stop`, the guard checks `(stop - 1) * pitch + 2 <= len(data)` in wide
arithmetic. If it passes, each write fits and the high word of each
multiplication is zero. The source reads have their own guard.

For a field at `origin + i * pitch`, the guard includes the origin.
With several streams, each pitch can have its own value. If each
equals the width of its field, the compiler exposes adjacent accesses
to the native compiler. Even overlapping rows keep their original
order. A descending read that feeds an independent forward write can
instead run in groups over the prefix where every access fits.

For [`copy_cells`](../tests/integration/typed_lanes/maps.vive), the source
starts at a byte offset and the destination starts at a cell index.
Run `vive loops core/tests/integration/typed_lanes/maps.vive copy_cells`
to see where each stream starts and how far it advances per iteration.
In JSON, `unknownAffineAccesses` lists sites without an address in the
initial analysis. Inspect the selected offer’s `variants` to see which
addresses the entry guards recover. Each `fittedArithmetic` row gives
the decision (`kind`), its instruction (`pc`), the index into `spans`
(`span`) and the factor that scales the sum to an address (`unit`).

A run of `n` four-byte cells starting at cell `first` fits when
`4 * (first + n) <= len(dst)` in mathematical integers. That one
test covers the cell index, its conversion to bytes and the width
of each write. The optimizer uses the same reasoning for a scaled
base plus a contiguous stride when it can account for all indexed
accesses. If a range fails to fit, the original loop preserves
wrapping byte offsets, checked cell offsets and any earlier writes.

Two streams can have different starting positions. For example,
[`copy_after_extent`](../tests/integration/typed_lanes/maps.vive)
writes at `src.len +% i`. The length can serve as the origin if
the whole view stays live and keeps its extent across the loop.
The transfer guard in the loop report includes that length. Subtracting a sum like
`src.len +% i` must account for both terms, so that form keeps
the scalar path.

An origin can also be a scaled word.
[`double_row`](../tests/integration/typed_lanes/words.vive)
writes at `row *% 2 +% i` and reads at
`(row >> 1) *% 4 +% (i >> 1)`. The first term in each address
stays fixed. The planner records its divisor and scale alongside
the advancing term. [`Capture.apply_value`](../Vive/Core/Optimize/Loops/Lanes/AccessProof.lean)
shows why the invariant product keeps its low word. Tests for
checked multiplication still apply. If the caller's bounds or a
preflight cover each view with a scaled origin, the original loop
needs no extra work to find the end of those rows. This holds even
when a lookup in another view still needs its own check. The planner
keeps that check. It can keep this schedule across calls
to scalar helpers. A helper that takes a view can introduce accesses
outside the caller's proof. The planner also keeps the original loop when
a scaled read and write would test the same view against itself.

For `data[start + i]` in a four-byte typed view, the index must be
at most `word.max / 4` before multiplication. Checking the high word
of the product for zero gives the same limit. The planner can clip `i` to
`len(data) / 4 - start` complete cells, taking zero if `start`
exceeds the cell count. Throughout that prefix, both the sum
and the byte offset fit a word. After the prefix the source loop
handles any wrapping addition, failed access or overlap in order.
[Cell capacity](../Vive/Core/Optimize/Loops/Lanes/AccessProof.lean),
[overflow proof](../Vive/Core/Optimize/Loops/Lanes/Bounds.lean),
[shifted float rows](../tests/integration/ambient_f32/rows.vive)

A loop that tests `i < stop` before each lap and increments `i` by one
visits `i = first + k` on lap `k`. The [trip and span proofs](../Vive/Core/Optimize/Loops/IterationProof.lean)
bound these visits even when a side exit ends the loop early. For a
view of four-byte cells indexed by `i`, the coalesced guard uses `stop <= len(view) / 4` even when the first cell seeds a
reduction and the loop starts at cell one. A view of exactly `stop`
cells then reaches the fitted loop. The [absolute counter proof](../Vive/Core/Optimize/Elision/OrderedProof.lean)
also covers a field offset within each cell.

When an earlier read contributes to an index, the [row planner](../Vive/Core/Optimize/IndexedRows.lean)
checks the stability of each distinct entry guard. It shares the
[loop invariant lookup](../Vive/Core/Optimize/Loops/Invariants.lean)
with the window and field planners. An inconclusive lookup falls back
to the original loop edges. The [arithmetic proof](../Vive/Core/Optimize/IndexedRows/Proof.lean)
covers wrapping word operations. The [edge checker](../Vive/Core/Optimize/Elision/Rows.lean)
validates each comparison and read bound the plan would omit.

An integer map can start at any index and visit consecutive cells of
different widths. If each stream uses the same index, take the smallest
of `stop` and the number of whole cells in each view. Subtract
`first` once, taking zero if the result would be negative. The
[prefix proof](../Vive/Core/Optimize/Loops/Lanes/AccessProof.lean)
shows that this gives exactly the same number of iterations as
clipping separately to each input and output. A short view resumes
the original checked loop at the first missing cell.

If the loop can contain at most one complete group, the planner chooses
a fixed size. For example, a loop over at most 17 bytes can process
16 at once. The entry test checks that the loop and every view reach
the end of that group. The compiler stages a complete group for one
contiguous write and leaves the tail to the original loop. A failed
entry test also takes the original loop, preserving every write before
a refusal. [`clip_whole`](../Vive/Core/Optimize/Loops/Lanes/AccessProof.lean)
proves that the capacity tests cover the requested group. The planner
checks read/write separation independently.

The [instruction counts](../Vive/Core/Optimize/Loops/Work.lean) used
for code growth charge at least one unit per site for both loops and
specialized calls. The estimate of execution work omits moves and
jumps. Each site contributes to its innermost loop, then each child
loop adds its total to its parent. Offers for one worker share this table
from the first query onward.

The [selector](../Vive/Core/Optimize/Loops/Select.lean) prices each
offer once per worker variant. Size and speed use the same growth
budget and [quotes](../Vive/Core/Optimize/Loops/Cost.lean) to choose
disjoint regions. The renderer reads the quoted minimum trip count
for the [selected offer](../Vive/Core/Optimize/Loops/Selection.lean)
or its fallback. A known trip count needs no guard.

The [cost model](../Vive/Core/Optimize/Loops/Pricing.lean) counts
the work of a partial group according to the schedule. A direct map
can save a bounds check per remaining element. A short bulk copy can
have a fixed cost. When the original loop handles the last elements,
the planner credits no savings there.

When an ordered loop with a call and a store can hoist just one check,
the planner prices the extra copy if the trip count is known and the
check fits a separate cursor whose view is never passed to a call.
For example, fitting the output cursor of a pixel loop can help the C
compiler eliminate bounds checks in an inlined input helper.

If a fixed input selects a loop that calls a helper on varying data,
the planner leaves the checks inside the loop when the new streams
would introduce its first extent guard. The guard keeps two copies
of each call alive and can prevent the native compiler from inlining
the helper. An existing extent guard or an output-only stream can
still benefit from preflight. This is a cost decision.

The address alone cannot establish that the index fits. For instance,
multiplying a 64-bit index by two discards its top bit. The
[stream validator](../Vive/Core/Optimize/Elision/Stream.lean) checks a
second equation for the index **at the multiplication**. For a checked
sum, it checks both the sum and the tested addend **at the comparison**.
The [approved plan](../Vive/Core/Optimize/Loops/Ordered/Plan.lean) carries
these [recurrences](../Vive/Core/Optimize/Elision/Stream/Certificate.lean)
and the entry facts that justify each merged window. A single stream
with its own cursor keeps that origin in its guard. For consecutive
cells the [span helper](../runtime/vive_views.h) checks the number
of whole cells available in the direction of travel. A backward
stream counts from the exclusive end of its first cell. A whole-cell
gate uses a forward stride. For example, a cursor that moves back
two bytes needs a descending span with the field's actual width.
If the end of the first cell wraps, a nonempty stream cannot fit.
A stream indexed by the loop counter can use the limit directly.

Predecessor lists and equations use the original instruction numbers
even when the loop body is noncontiguous. On each internal edge admitted by the guards,
the table supplies a predecessor equation for every fact required at
the next instruction. Success and refusal share one recurrence check
when their target, write set and assignment are identical.
The planner checks the margins for all fields in one search. If any
margin remains unproved, it tests each field’s endpoints.
The renderer reads the [scratch and transfer plan](../Vive/Core/Optimize/Loops/Ordered/Body.lean)
and [arithmetic and field guards](../Vive/Core/Optimize/Loops/Ordered/Guards.lean)
without importing the searches that select them.
On each admitted lap, [`Approved.fitted_arithmetic`](../Vive/Core/Optimize/Elision/OrderedProof.lean)
proves that the index meets its literal upper bound (`scaledIndex`),
that the high word of a product is zero (`highZero`), or that a sum
is at least the base (`aboveBase`) or the lap term (`aboveLap`).
When a rule fails validation, the optimizer can retain other
arithmetic facts and the access proof.
The same rule applies if the loop cursor begins at a cell chosen by the
caller. In `mark_cells`, an early return can succeed before a short
buffer runs out. The original loop handles that case when the whole
requested interval does not fit.

Some cell indices need no dynamic overflow test. For a word mask,
`64 - clz(mask)` ranges from 0 to 64, so scaling a bit position below
that limit by a small cell width always fits. Both `clz` and `ctz`
return 64 for the empty mask. Subtracting one from the width in that
case can wrap. The SSA optimizer and the translation validator share
the [bit-count rule](../Vive/Core/SSA/WordFacts/Transfer.lean).

A loop reading the tags of complete records can start at any record.
In [`tag_digest`](../tests/integration/loop_affine/kernels.vive),
the last possible tag ends at `4 * (source_bytes / 32)` bytes. The
counted loop tests that endpoint before using its unchecked reads. The
type-derived maximum is useful for proving the multiplication fits,
and the actual limit lets short, complete tables take the same path.
The original loop handles an empty interval or an incomplete table.

For a [series of byte windows](../tests/integration/typed_lanes/maps.vive),
`mark_rows` uses the loop index to open each row. When the layout stays
fixed, one test covers the first and last window, even with a negative
pitch. Rows may overlap. The loop still opens, edits and closes them in
order. If a guard fails, the original loop runs, so a write before a
refused access still takes effect. Empty windows also use the original
loop. [Entry guards and proofs](../Vive/Core/CountedAccessBounds.lean)

A sequence of complete, contiguous cells whose literal has the same
byte in every position is a byte fill in either byte order. For
example, four-byte writes of `0xa5a5a5a5` repeat the byte `0xa5`.
On short spans the first and last fixed-size stores cover every byte
and agree wherever they overlap. If the starting offset is unknown
and the index is a byte cursor, the guard checks the start and the
number of bytes together. For a scaled index such as `4 * i`, the
limit can also bound the multiplication. For example, `copy_rgb`
copies three-byte cells at `src + i` and `dst + i`. Fitting both spans
proves that the additions and the byte offsets fit, so a bulk copy
can cross all four tests. For an explicit product, a fill restores
zero in any local that keeps the high word. A local that keeps the final byte offset recovers
it from the fitted first offset and the number of cells.
The final scalar lap computes other observed values. If the span exceeds the destination,
the original writes stop at the first incomplete cell and keep the
earlier cells. [Ordered transfer examples](../tests/integration/ordered_loops/transfers.vive)

A [bare worker](../tests/integration/checked_optimizer/HostViews.lean)
can receive a view descriptor by address. When fitting a counted
byte loop or a group of lanes, the worker checks that no output
view can overwrite a descriptor used by the group. Lane maps can
then save the addresses and lengths for all their iterations.
Bulk copies and fills use the same check. On overlap, the original
loop sees any new pointer or shorter length on its next access. The
[native cases](../tests/integration/checked_optimizer/host_driver.c)
exercise both effects.

When copying bytes into a view or appending them to a buffer, a checked
cast can preserve the original load. For example, `u8(b)` covers every
value read by `for b in src` over `bytes`. A chain of casts can use the
same bulk transfer if each type admits the whole encoded range. A
conversion to `range<1,40,u8>` keeps the check and stops at the first
invalid value, after any preceding writes. The
[conversion lemma](../../proofs/lean/ViveProofs/Arithmetic/Widening.lean)
proves this range test preserves the integer. The
[append model](../Vive/Core/Optimize/Loops/BulkProof.lean) describes
the prefix on capacity refusal.

If a local keeps the last value read, the bulk copy recovers it from
the final destination element. That element contains the right value
even when the ranges overlap and earlier writes feed later reads.
The loop performs its last iteration in source order if it writes the
value through an argument or if another final value cannot be recovered.
If a copy returns success immediately, it can discard private word temporaries.

An [ordered copy](../runtime/vive_views.h) covers two equal byte counts.
The helper subtracts the lower address from the higher one. A distance
at least as large as the count means the ranges are disjoint. If the
ranges overlap, the traversal direction determines whether an earlier
write feeds a later read.

When each store feeds the next read, the first cell in traversal order
supplies the entire run. For one-byte cells the helper reads the first byte
(the last byte in memory when traversing backward) and fills the
destination with `memset`. For wider cells it rereads the first cell
on short runs and doubles the completed period on longer runs.
The [header proof](../../proofs/lean/ViveProofs/Renderer/Copying/Ordered.lean)
equates these schedules with successive whole-cell reads and writes
on the modeled 64-bit byte heap.

If a bulk transfer tests a word for zero before each unit decrement,
its entry value gives the lap count directly. The ordered copy checks
both spans against this count. For an in-place byte countdown, the
[exit proof](../../proofs/lean/ViveProofs/Renderer/Views/Relocate/Replay.lean)
recovers the same final byte, cursors and exit with or without a
scalar last iteration. The [scalar test](../../proofs/lean/ViveProofs/Renderer/Views/Relocate/Rows.lean)
checks which branch of the emitted comparison means exactly zero, in
either operand order. The complete ordered shortcut needs at least two
fitted bytes and reads the high destination byte going forward or the low
byte going backward. Run `./vive coverage core/bench/byte-ranges/scan.vive observe_down`
to see each profile’s helper and its assumptions.

For a complete directional move, C tests the lower endpoints of both
ranges. If subtracting the count wraps either descending cursor, the
span cannot fit. The [guard proof](../../proofs/lean/ViveProofs/Renderer/Views/Relocate/WholeExpr.lean)
covers these inputs. When the guard has its own label, the C reader
checks the move against the scalar loop. The two cursors can advance
in either order. Both updates precede the byte read in a descending
scan and follow the store in an ascending scan. For ordinary wrapping
words, `1 + i` and `i - 18446744073709551615` advance by one.
The [row proof](../../proofs/lean/ViveProofs/Renderer/Views/Relocate/Rows.lean)
checks each cursor and the countdown in the order emitted. A jump
before a load, store or update also counts as a step each time the
scalar loop takes it.

[Window analysis](../Vive/Core/Optimize/Loops/Backing.lean) keeps each
successful byte borrow attached to its allocation. A nested window adds
its start to its parent’s offset. A row selected by a signed pitch
keeps its width, but its offset can vary. This matters when rows
overlap. The [separation query](../Vive/Core/Optimize/Loops/Backing/Descriptor.lean)
uses the known ranges and the caller’s loans. The table retains the
slot types used by the analysis, with a proof that they match the
checked declaration. Unresolved byte views need a runtime check.

For a rendered copy, the
[separation proof](../Vive/Core/Native/Transfers/Separation/Propagation.lean)
follows required range pairs back through calls and named byte windows.
Opening a window transfers its parent's separation from the other range.
A refused open keeps the old descriptor. Ending the loan clears the slot.
Directly lent descriptors must survive both call exits. This lets
[`byte_copy_rows` and `byte_fill_rows`](../std/strided_copy.vive)
use named mutable windows and still prove the speed-profile copy.
Distinct slots alone cannot establish that a window and its parent
are disjoint.

For a counted byte append, the compiler first checks capacity and separation from
the source. It can skip the separation test for a fresh allocation.
If either test fails, the original loop runs. A repeated byte needs
only the capacity check, even when there are no reads. A disjoint copy of up
to 64 bytes or 16 elements uses at most two fixed-width transfers.
The [copy proof](../../proofs/lean/ViveProofs/Renderer/Copying/Plan.lean)
checks that they cover the range exactly. In speed builds the byte
copy routine exposes the selected width at both transfer sites. The
native compiler chooses how to implement each transfer. Larger copies
use one `memcpy`.

### Repeating a wire-format field

The [byte loop](../bench/optimizer/byte-loops/loops.vive) writes one
integer in the requested byte order at each position. The compiler can
encode the value once if it stays unchanged and every store fits.
On a short view or an out-of-range value, the original loop preserves
the prefix and reports the first refusal.

For a 2-, 4- or 8-byte field the speed profile repeats the encoded
bytes in ordinary C. Its last block can overlap earlier writes because
each block starts on a field boundary and repeats the same value.
The [memory proof](../Vive/Core/FieldFillBounds.lean) covers both traversal
directions. It does not certify the C text or the native compiler.

### Copying and filling typed ranges

The [typed view examples](../tests/integration/object_views/access.vive)
use ordinary assignments. When the loop only advances the index and
writes one whole element, look for `typed range copy` or `typed range fill`.

- A copy from a slice or another view can use one bulk transfer if both
  ranges fit and are disjoint. Open subranges first when the starting
  offsets differ.
- A fill repeats an invariant value through the requested range or
  the end of the view, whichever comes first. The native compiler sees
  consecutive typed stores. It can use vector stores or `memset` for a
  repeated byte. For a literal fill with fewer than 16 known iterations,
  it can unroll the original loop.

Both require an element with no padding or invalid bit patterns. A short
copy runs the ordinary loop. A short fill resumes that loop at the
first unavailable element. Both preserve the writes before refusal.
An explicit `view.open` checks the whole range before any loop writes.

For a worker that fills consecutive bytes, the planner follows each
caller’s view back through slices and branches to its array field.
If every field is shorter than one bulk group and the view stays the
same size, an in-bounds forward fill keeps the ordinary C loop.
Try `./vive coverage core/tests/integration/object_views/access.vive field_suffix`
to check a call that fills a suffix of an array field.

A [sum of packed pairs](../tests/integration/object_views/proofs.py)
reads four complete 16-bit values from a nine-byte record field.
The planner follows the local view back to the field. For a read-only
reduction with a single contiguous, proven access, it keeps the
ordinary loop if one group needs more bytes than the field can hold.

For a guarded byte fill, the [C model](../../proofs/lean/ViveProofs/Renderer/Views/Paint/Machine.lean)
counts the scalar labels through the final test, including jumps from
a range binding to the store. The bulk write leaves the same bytes
and final index. For example, [a caller of `bits_write_unary`](../../proofs/lean/checks/ViewServices.lean)
clears ten whole bytes between two partial bytes.

A typed store exposes each short scalar array as a fixed element loop.
This lets a native compiler keep up to 16 lanes in registers when the
source is a resident value or a record assembled from projected fields.
The [field analysis](../Vive/Core/Optimize/RecordFields/Transfers.lean)
selects corresponding array loads for the same treatment. Other loads can
still use a block copy. The snapshot protects overlapping writes, and
each store preserves destination padding.

Packing or unpacking a single-field wrapper can move a large nested record
on every iteration. For example, a [B-tree set](../std/btree_set.vive)
wraps the map cursor it uses to retain entries. In speed builds,
the [worker](../Vive/Core/Native/Instructions/Aggregates.lean) exposes
the fields along a single chain of products so the C compiler can keep
them in registers. Variants and foreign layouts move as units.
Unoptimized and size builds use whole-record assignments.

For a buffer, the initialized length can itself advance the loop.
In [`push_until`](../tests/integration/ordered_loops/transfers.vive),
each successful append advances toward the requested end. A byte fill
uses `memset`. For a wider scalar the native compiler sees consecutive
typed stores. A copy can
read `src[rows.len]` at the same index it appends to. If the loop appends
a whole scalar slice each time, a one-element slice can supply the fill
value. The worker reads it once if at least two appends fit. Otherwise it
uses the original whole-slice appends. An empty append cannot advance
this loop. [`vector_from_slice`](../std/vector_from_slice.vive) enters it
only for a one-element source.

The compiler batches the prefix that fits the requested length, the
reserved capacity and any source. It resumes the original loop at
the new length, so the first failed read or put takes its usual exit.
An overlapping copy stays in source order.
[`vector_extend_to`](../std/owned-vector.md) uses one checked fill with
an up-front capacity test. If there is too little capacity, it refuses
before writing. The [fill certificate](checked-declarations.md#what-does-the-native-plan-preserve)
covers its typed stores and length update. To inspect the ordinary loop plans
in the [buffer examples](../tests/integration/ordered_loops/transfers.vive),
run these commands from `core/`.

```sh
vive loops tests/integration/ordered_loops/transfers.vive append_runs --proc push_until
vive loops tests/integration/ordered_loops/transfers.vive append_slice --proc copy_until
vive loops tests/integration/ordered_loops/transfers.vive repeat_slice --proc repeat_until
```

The [element proofs](../../proofs/lean/ViveProofs/Renderer/Copying/Elements.lean)
relate bulk byte effects to ordered element stores. They assume fitted,
initialized storage.

For a call-free worker with one accelerated copy from a view or host
slice, or one fill from a live record or integer, the [C reader](../Vive/C/Objects/Bulk/Reader.lean)
also checks the guard, loop and continuation. A record fill can read the
original seed directly or through a private copy. For an integer fill,
the guard and the store must read the same live slot with the same C type.
From `core/`, run
`vive coverage tests/integration/object_views/access.vive copy_span`
or replace `copy_span` with `copy_pairs`, `fill_pairs` or `mark_run_end`. Check `renderedWorker` and
`renderedExport` for the individual entry.

The [worker proof](../../proofs/lean/ViveProofs/Renderer/Objects/Bulk/Profile.lean)
compares both build configurations. The [fill proof](../../proofs/lean/ViveProofs/Renderer/Objects/Bulk/Fill.lean)
shows that a nonempty run reaches the same allocation bytes, cursor and
private element slot as the checked loop. A short destination therefore
reaches the original refusal edge with all earlier writes visible.
A fitted, disjoint copy recovers the last element from the destination
and any slice pointer from the source. The
[copy proof](../../proofs/lean/ViveProofs/Renderer/Objects/Bulk/Copy.lean)
shows that every slot and byte matches the checked loop before execution
continues. If the helper declines the copy, the original loop runs. For a [slice copy](../../proofs/lean/ViveProofs/Renderer/Objects/Bulk/Slice.lean),
the checked loop borrows each element before copying it. Each incoming
slice occupies a separate, immutable allocation in the model. The region
index is its parameter position, and the first element is at offset zero.
Ordinary views use other regions. The host must
supply the initialized slice elements in the declared layout.
The C toolchain and host memory still have to satisfy the reported assumptions.

### Read and write consecutive fields of a word

In a wrapping loop, consecutive fields can contribute directly to their
positions in a 64-bit word.

<!-- vive:check -->
```vive
arithmetic wrapping

pub fn load(src:bytes) -> result:word
  bits := 0
  for i in ..src.len
    bits |= src[i] << (8 * i)
  return bits

pub fn store(edit dst:mutbytes, value:word)
  for i in ..dst.len
    dst[i] = value.bits[8 * i,8]
```

The [lane matcher](../Vive/Core/Optimize/Loops/Lanes/PackedWord.lean)
also accepts 16- and 32-bit little-endian fields and updates by XOR or
addition. The shift advances by the field width and wraps at bit 64.
After clipping to the accessible prefix, native code processes complete
words and successively smaller pieces. A displaced stream uses complete
groups and finishes its tail in the original loop. The final register
values come from the last committed lap. An out-of-bounds access resumes
at the same scalar instruction after the prefix stores.

For a nonzero initial cursor a merged field can cross bit 63. Rotating
each piece keeps the original positions across that boundary. The
[field proofs](../Vive/Core/Optimize/Loops/Lanes/PackedWordProof.lean)
establish the single-field shift and each doubling, including the merge
with an arbitrary accumulator. The [packed-field fixture](../tests/integration/loop_qualification/packed_word.vive)
uses static rows to vary the field width, origin and update. To inspect
one generated procedure, run this command in `core/`.

```sh
lake exe vive loops tests/integration/loop_qualification/packed_word.vive sum_u16le_shifted --json
```

The [native check](../tests/integration/loop_qualification/packed_word.py)
exercises shifted starts, unaligned views and partial writes.

### Reading a lane schedule

For a shrinking conversion within one buffer, look for `forwardOnly` and
`laneOutput.stagedLanes`. The compiler checks that earlier writes end before
later inputs begin. It reads a group into temporary results before writing
them back. The last incomplete group runs in source order. Expanding or
shifted writes that can reach a later input still need an overlap check.

When a condition outside the loop chooses between a separate input
and the output itself, a full rectangle can reuse that choice.
For the separate input, the compiler uses the loan or storage proof
of disjointness. For the output, it checks that the pitches match
and that each row either reads the same cells it writes or reads
a disjoint range. If row zero matches but row one reads the previous
store, [`selected_inputs`](../tests/integration/typed_lanes/maps.vive)
shows why the loop has to keep the original order.

When a group stages several fields, each record's fields sit together in
the temporary buffer. On success the worker writes them in source order,
leaving gaps untouched. On refusal it replays the group from its first
iteration so earlier writes remain visible.

For a shift, the compiler uses the [bound at the loop header](../Vive/Core/Optimize/Loops/Lanes/Bounds.lean)
if the operand stays fixed. The same slot can supply a 32-bit value to
one loop and a full word to another. A moving cursor needs a bound that
covers its value in each lane.

A checked floating instruction can set a sticky flag or trap even if
the next access refuses. [Scalar emission](../Vive/Core/Native/Scalar.lean)
makes the inputs and result observable to GCC at that instruction. This
also orders it against stores. Clang uses constrained arithmetic and
hides constant operands that could fold under the wrong rounding mode.
An outlined ambient expression executes in its caller's controls.

A fitted group [captures](../Vive/Core/Native/LaneInputs.lean) its
scalar inputs and view bases before the lane loop. A fresh zero supplied
by the [runtime](../runtime/ieee.h) distinguishes its evaluation from
an earlier one across a provider call. It also prevents an identity
such as `x * 1.0` from losing the invalid exception on a signaling NaN
when the compiler simplifies the integer expression for `1.0`. All
accesses to one view share its captured base. A worker whose transitive
effects exclude providers, allocation and release can share the capture
across groups. A speculative cast that can rewind status takes a new
capture. The [row tests](../tests/integration/ambient_f32/probe.c) clear
flags and change rounding between two fitted loops, and exercise a
trapping product before a short second read.

A packed floating-point map may need to replay operations to preserve
exception flags or `errno`. It restores the state from before the group,
executes that group in order, then resumes packed execution. A single
exceptional value need not slow the rest of the row.
[Independent binary32 arithmetic](ieee/README.md#independent-packed-arithmetic)
can commit the whole group even when a result is infinite or NaN.

A lane that truncates a float carries its integer destination type.
The emitter tests the encoding before the cast. Signed casts accept
the exact negative endpoint. Unsigned 64-bit results below $2^{63}$
can use the same native conversion as signed results. Values outside
these fast paths go back to the original checked operation. For
example, truncating $-0.75$ to an unsigned integer still gives zero.
[Admission proofs](../Vive/IEEE/TruncationBounds.lean)

When the last conversion check comes before the first floating effect,
the ordinary loop can test, convert and publish one cell at a time.
If the test fails, it resumes the checked loop at that cell. The packed
loop tests all the encodings before converting them. Neither needs to
roll back earlier arithmetic. If the ordinary loop reads before writing
one output stream, it preserves even a write into the next cell's input.
Only the packed loop then needs to check for overlap. Short inputs skip
group setup.

The [conversion planner](../Vive/Core/Optimize/Loops/Lanes/Conversion.lean)
can often decide whether a group needs replay from the original integers.
It bounds each binary64 result by a power of two and tracks whether
that result can be negative.

- An ambient conversion rounds an unsigned word under the caller's rounding
  mode. A word below $2^k$ can round up to $2^k$, so the planner first
  uses the full proved width. If a later result needs a smaller bound,
  it retries with an exact $2^{53}$ input limit that the group tests
  before conversion. The admitted group can then convert these nonnegative
  words using a signed integer instruction.
- With magnitude bounds $2^a$ and $2^b$, the product fits within
  $2^{a+b}$. Addition and subtraction need at most one extra bit over
  the larger operand. Division by a nonzero integer keeps the bound
  of the numerator.
- With unsigned word inputs, `n / d` and `n * (1.0 / d)` are at most
  $2^{62}$ when $d \ge 4$, even if the numerator rounds up to $2^{64}$.
  For smaller positive divisors, the planner checks the numerator’s
  bound on the selected arm. It uses cached integer ranges and retains
  the test for zero. The two forms keep their different rounding steps.
- The bound must fit the destination and the native signed conversion.
  An unsigned destination also needs a nonnegative result.

For example, the [trial digit](../tests/integration/ambient_f32/wide.vive)
computes `digit * (1.0 / divisor) + 0.5`. The masked digit and the
reciprocal have known bounds. Only the divisor needs a runtime test.
All tests use inputs available before the first floating effect.
A later masked integer can use its proved bound without an early read.
If a check fails, the scalar loop preserves the writes and flags
through the first refusal. If the checks pass, the whole group runs
under the caller’s rounding mode without saving and restoring flags.

The trial reads the low 48 bits of small divisors and the high 48 bits
of larger ones. The comparison that selects the shift bounds each
input range. If a shift leaves every nonzero input positive and the
mask covers every possible remaining bit, the window is zero exactly
when the input is zero. The [word analysis](../Vive/Core/SSA/WordFacts/Shift.lean)
proves this rule. The loop can test the original word before computing
the window, both for source predicates and during preflight. If either
arm could discard the last set bit, it tests the window itself.

The [rounding and truncation lemmas](../../proofs/lean/ViveProofs/Arithmetic/Ambient/Threshold.lean)
show that all modeled rounding directions respect a representable
power-of-two bound and that a bounded encoding can be converted.
The compiler's propagation of these bounds and the emitted native
instructions are exercised by differential tests.

The ordinary C emitter uses the same integer tests for a fitted map.
Only dependencies of those tests run during preflight. Floating operations
that set flags run after the group passes. The emitter checks separation
over the full prefix so that stores preserve the tested operands.
Once a full group fits, it can continue through
a shorter final group. Each iteration observes the truncated values in
a fixed buffer of `VV_IEEE_GROUP` lanes, including values used only
for their floating effects. The tests check flags and the output prefix
in all four rounding modes. One row writes a zero quotient over a
later divisor in the same bank. Its first refusing division must raise
divide-by-zero and stop before the following 0/0.
[Packed emitter](../Vive/Core/Native/PackedLanes.lean),
[scalar group emitter](../Vive/Core/Native/LoopLanes/Group.lean),
[boundary test](../tests/integration/ambient_f32/wide.c)

After an operation that uses the caller's floating-point controls, a
loop can still select between two pure results. For example, an
[optional sign change](../tests/integration/ambient_f32/rows.vive) after
division leaves the division and its flags in the same position. The
planner joins the two results within each lane, even when the same
condition applies to the whole loop.

When a group already extracts the exponents of two or more checked
binary32 results, it can reuse them. The largest exponent in each
lane is 255 exactly when one of those results is infinite or NaN.
One comparison then covers them all. Other results keep their own
checks. [Example with two squared values](../tests/integration/typed_lanes/maps.vive)

For short rows in the same mutable view, one extent check can cover both.
In [`brighten`](../tests/integration/typed_lanes/maps.vive), the loop
keeps the larger of two big-endian 16-bit values at each of 23 positions.
If the later row fits and the starts are equal or at least 46 bytes
apart, the compiler can stage complete groups and write the tail directly.
It renders the same expression for every group. The C compiler chooses
instructions. A shifted overlap runs in source order. A short view or a
nonzero starting index uses the usual clipped prefix.

In `tagged_rows` the loop starts at zero. Reading the tags after the
two rows proves both extents. Each start is a multiple of 68, so distinct
rows cannot overlap. The [entry analysis](../Vive/Core/Optimize/Loops/EntrySpan.lean)
uses facts from successful accesses on every incoming path. It checks
that neither the ordinal multiplication nor the tag offset can wrap.
For `tagged_sum`, two inputs feed a third row. The planner checks
each input against the output, so the sources can coincide. For
an in-place map of one row the same proof checks its extent once.
Different strides can work too. Suppose the rows hold 64 bytes.
An output at a multiple of 128 and an input at a multiple of 192
either start together or are at least 64 bytes apart. The greatest
common divisor of their strides gives that minimum distance.
Lean proves this arithmetic rule. Finding the strides and translating
the plan to C remain trusted compiler steps.
With zero start, full fit and separation, the emitter omits the fallback and asks
the native compiler to unroll the inner group. The compiler can then
combine its loads and stores even if the enclosing branch is rarely taken.

The [choice of schedule](../Vive/Core/Optimize/Loops/Lanes/Body.lean) is a cost
estimate. For multi-byte cells, it favors lengths above two groups where
the number of groups is at most the number of lanes in one group. Byte
stores use direct addressing. The
[extent and separation proofs](../Vive/Core/Optimize/Loops/Lanes/AccessProof.lean)
apply independently of the group size.

A packed store of up to 32 bits can use just the low word through
several additions, multiplications, subtractions or bitwise operations.
The planner follows the uses backward. A selection passes the required
width to its two arms. A comparison can also use the low 32 bits when
each operand’s nonnegative values stay below the other’s projected
negative values. For example, a wrapping difference capped by a small
unsigned limit can often use 32-bit subtraction and minimum throughout.
The [comparison proof](../Vive/Core/Optimize/Loops/Lanes/WidthProof.lean)
uses the same ranges as the signed conversion proof.
An arithmetic right shift of an 8-, 16- or 32-bit signed value takes
the low bits of its input and reduces the distance modulo the declared
width. Its two operands therefore need only their low 32 bits, even
when the result is read as a signed 64-bit word. The planner sign-extends a
complete byte or halfword with a shift of zero at the cell width. For a
field of at most 32 bits inside a wider value, it moves the sign bit to
bit 31 before shifting right. The [field identities](../Vive/Core/Optimize/Loops/Lanes/WidthProof.lean)
justify both forms. If the high bit of a signed byte or halfword selects
between the word and its wrapping negation, the planner uses the magnitude.
For a sign-extended 32-bit word, comparing the low 32 bits of both
candidates gives the full unsigned magnitude even at the signed minimum.
The native temporary can hold that result in 32 bits.
In [`signed_cells`](../tests/integration/typed_lanes/words.vive), the
magnitude of a signed byte is added to a signed halfword.
Packed conversion of a signed word to binary32 uses a signed 32-bit cast
when the word fits that range. `signed_float` shifts the low byte of a
wider cell by nine at byte width, then converts the signed result.

A sum of products feeding
a signed 32-bit cast can accumulate in 32-bit lanes. Addresses, full
word shifts, checked exits and live register writes keep their operands.
In [`shared_product`](../tests/integration/typed_lanes/maps.vive),
the first product decides a comparison against the largest 32-bit word,
while only the low word of the second product reaches the destination.
The packed emitter can use a narrow multiply for the second product.
[Demand analysis](../Vive/Core/Optimize/Loops/Lanes/Widths.lean),
[modular arithmetic](../Vive/Core/LowWordBounds.lean)

At the loop header the checked frame says which scalars can carry
values from one iteration to the next. The lane planner retains those
scalars, the formals and any addressable places. When the loop writes
memory, it omits writebacks of temporary values that are dead at the
header. Read-only scans and reductions retain the entire scalar frame
at the end of each group. The independent C checker compares every
slot for these loops. Refusal conditions, stores and floating-point
effects remain observable.

A counted loop can carry several independent floating-point accumulators.
For example, `ordered_sums` reads five streams and adds each sample to
its own sum. The GNU C schedule checks the entire input range, transposes
a tile of samples into columns, and applies each column in order. Up
to four packs of independent accumulators share a loop over the samples.
This lets the processor start another pack while an addition completes.
Larger families split into balanced batches to leave registers for the
input tiles. The schedule fills a short pack by repeating one active lane
and reads the final samples individually. It combines the NaN bits of
all packs and tests the resulting word once. A NaN in any sum replays
the original counted loop before publishing results, preserving scalar
payload selection. The schedule
requires masked exceptions and the ordinary floating-point controls.
[Matcher](../Vive/Core/Optimize/Loops/StreamFold.lean),
[lane order](../Vive/Core/Optimize/Loops/StreamFoldProof.lean),
[scheduled updates](../Vive/Core/Native/StreamFold.lean),
[five-stream example](../tests/integration/typed_lanes/maps.vive)

When each stream starts with its first cell, a complete vector of FP32
sums uses the transpose on both compilers, including short loops.
The planner follows the incoming SSA values through the reinterpretation
of each byte load. The scan still checks the actual bits. When every seed is
bitwise positive zero, the first updates can be redundant. The schedule
compares 64-byte blocks of raw samples across all streams. It skips
all-zero blocks, then resumes at the first 64-bit word with a set bit.
Every skipped add is +0 + +0 under the admitted floating-point controls.
A negative zero or any NaN enters the ordered updates, and a scalar
replay starts from the original index and seeds.
[Zero-prefix proof](../Vive/Core/Optimize/Loops/StreamFoldProof.lean),
[seeded cases](../tests/integration/typed_lanes/map_arithmetic.py)

Each stream may start at its own constant byte offset, including
overlapping windows of one input. The largest offset in each view and
the exclusive stop must fit before the schedule reads any samples.
A fixed element of a procedure-local floating-point array can carry
one sum when the reads come from parameters. In [`row_sums`](../tests/integration/ambient_f32/rows.vive),
each addition first converts subnormal operands to signed zeros. The
planner recognizes a shared threshold and bit mask on either operand
when all exponent bits being set makes the filter preserve the input.
A NaN thus propagates to the final check even across filtered updates.
For ambient arithmetic the GNU and Clang schedules use the caller’s
rounding mode and require masked exceptions. If a view is short, the
original ordered loop includes exactly the operations before the refused
read, with their floating-point effects.

A column fold starts with a checked series of byte windows. The first
pass copies its first row to the destination. Each subsequent row applies
one basic floating-point operator to the corresponding cells. If a final
integer selection overwrites every possible quiet NaN, the compiler keeps
the cells in registers through the entire series and applies the selection
before storing each result. The source expresses the column count in whole
cells of the checked view. The schedule checks capacity, separation and
floating-point controls before reading the seed. Input order within each
column stays the same for either sign of pitch. The last two register
groups can overlap within a row because they compute the same result and
flags on the duplicate cells.

The [column planner](../Vive/Core/Optimize/Loops/Columns.lean) starts at a selected
copy and looks for the update inside the following row loop. When an
ordered bulk copy wins, a viable lane plan at the same header can still
identify the seed. The optimized entry tries the series first. If its
guard fails, the selected copy runs. The update can use checked arithmetic.
If a row fits, the sum of its byte offset and the scaled column index fits
too. The [address proof](../Vive/Core/Optimize/Loops/Lanes/Bounds.lean)
justifies dropping that overflow test in the combined loop. Without the
final NaN selection, each loop keeps its own schedule so the arithmetic
can preserve observable payloads.

[Shape and window](../Vive/Core/Optimize/Loops/Lanes/Pitched.lean),
[lane order](../Vive/Core/Optimize/Loops/StreamFoldProof.lean),
[masked NaN proof](../Vive/Core/Optimize/Loops/Lanes/FrontierProof.lean),
[register groups](../Vive/Core/Native/RepeatedLanes.lean),
[reversed and short rows](../tests/integration/typed_lanes/map_arithmetic.py),
[compare normalized column folds](../bench/optimizer/README.md#compare-a-normalized-column-fold)

## What additional loop structure buys

The compiler estimates how many separate byte ranges a group touches.
Adjacent pixels share a range. Reading one pixel from each of four
widely spaced rows costs four loads, even if the arithmetic can run
in one group. An inner loop and a tiled rectangle use the same estimate
when they compete for the same instructions. This affects the estimated
runtime. Accessing more ranges does not itself enlarge the loop body.
A tiled copy pays the same per-row cost as a fitted inner loop.
The tile also brings successive uses of each memory range closer
together. A packed transpose has a separate cost for the interleaves
and for the remaining strips. The rectangle pays for the extent checks
once, even when it is too narrow to contain a complete tile.

In Lean, [`Affine.Plan.transposeCopy?`](../Vive/Core/Optimize/Loops/Affine/Transpose.lean)
returns the two accesses for a packable copy. Read its element width
from `copy.input.width`. `Affine.Plan.copy_covered` proves that both
accesses belong to one stage and have the required contiguous strides.

Use checked element indices in a [padded transpose](../../benchmarks/cases/ports/ffmpeg/video/transpose/rgba.vive).
The planner uses the row and column bounds to show that each product,
sum and conversion to bytes fits in a word. It replays the arithmetic
checks before selecting a packed copy. An unresolved check rules out
this copy. A short source or destination uses the original traversal so
a refusal leaves the same prefix of completed writes.

A known trip count and a stable descriptor can move repeated checks to the loop entry. A proven stride can separate writes and allow groups of iterations. A legal affine schedule can reorder a nest. A contiguous nest with a known outer trip and a single latch can also stay a C loop that Clang may unroll. The [historical implementation walkthrough](https://github.com/vive-code-lang/vive/blob/55943b26ed1de6a2b16035995934688ecf4091a6/core/design/loop-optimizer.md#what-additional-loop-structure-buys) traces transfer, map, collection and affine cases at its recorded revision.

The `ordered` affine schedule visits every column in source order. Even when
the cost model prices a group of columns together, the emitter keeps the
whole row in one loop. This lets the native compiler recognize fills and
choose a vector width. A two-dimensional tile changes the visit order, so
the emitter retains its row and column boundaries.

## Inspect, test and measure

From `core/`, check the selection and the observable behavior separately. The first runner checks the reported recipe and fields for `scatter`. The second uses independent expected bytes and status to check both reference execution and native calls, including partial writes and short windows.

```sh
python3 tests/integration/loop_report.py
python3 tests/integration/typed_lanes/map_windows.py
```

When adding an offer kind, give it a public spelling and register it in
the [profile reader](../Vive/Core/Optimize/Loops/Policy.lean).
For each offer, the [native backend](../Vive/Compiler/LoopReport/Recipes.lean)
fills in a [report recipe](../Vive/Core/Optimize/Loops/Report/Recipe.lean)
with the label, guards and lane outputs. The
[text and JSON renderers](../Vive/Core/Optimize/Loops/Report.lean)
combine that description with the selection and the region facts.

For a new schedule, update its [report case](../tests/integration/loop_report.py). Choose an input where resuming at the wrong iteration would change a result or a byte in memory. Add it to the [word](../tests/integration/typed_lanes/words.py), [Sobel](../tests/integration/typed_lanes/sobel.py) or appropriate map client below.

From the repository root, `./dev check loops --test core/tests/integration/typed_lanes/check.py` runs all six clients. Replace `check.py` with [`maps.py`](../tests/integration/typed_lanes/maps.py) for all four map clients or with a single filename to check just that behavior.

| Behavior | Map client |
| --- | --- |
| Ordered reductions, counts and numeric conversions | [map_arithmetic.py](../tests/integration/typed_lanes/map_arithmetic.py) |
| Floating-point flags, table lookups and loan overlap | [map_effects.py](../tests/integration/typed_lanes/map_effects.py) |
| Predicates, masks and conditional writes | [map_masks.py](../tests/integration/typed_lanes/map_masks.py) |
| Cell windows, record stores and planar rows | [map_windows.py](../tests/integration/typed_lanes/map_windows.py) |

To check plan selection and execution on the modeled machine, run
`./dev check loops --test core/tests/integration/loop_plans/Replay.lean`.
The driver builds one [Lean executable](../tests/integration/loop_plans/Replay.lean)
and runs six clients. Pass a single client path, such as
`core/tests/integration/loop_plans/Reference.lean`, to isolate its cases.
To supply a different packet, multiview or affine fixture, run
`lake exe loopPlans maps FILE`, `lake exe loopPlans reference FILE` or
`lake exe loopPlans affine FILE` in `core/`. The fixture must still
satisfy the selected client’s expectations.

To check [linear byte folds](../tests/integration/loop_qualification/linear_fold.vive),
run `./dev check loops --test core/tests/integration/loop_qualification/linear_fold.py`.
For each recurrence the client inspects the selected
plan and compares Reference and C with an independent bit-at-a-time calculation.
The fold also handles unsigned integer XOR, AND, right shifts, equality and
casts when the symbolic lap preserves their values and cannot refuse. In
`typed`, a checked index narrows the fast path's endpoint. Longer inputs
run the original loop, including its first failing conversion. Shorter bit
recurrences, a live bit, a byte-dependent refusal and nonlinear feedback
keep scalar execution.

For a linear table, the [block identity](../Vive/Core/Optimize/LinearByteFold/Algebra.lean)
proves that combining byte lookups gives the same state as successive
updates. The C reader cannot yet verify the optimized loop. For `typed`,
disabling derived folds selects the scalar worker and gives `proved` for
`renderedViews` and `renderedExport`. Use the same pass selection when
emitting that worker.

```sh
file=core/tests/integration/loop_qualification/linear_fold.vive
core/.lake/build/bin/vive coverage "$file" typed --without derived-folds
core/.lake/build/bin/nativeC export "$file" typed vive_typed --without derived-folds
```

For [affine transfers](../tests/integration/loop_affine/check.py), run
`./dev check loops --test core/tests/integration/loop_affine/check.py`.
The client compares Reference and C with independent byte images,
including the prefix written before a short read or store. It checks
overlapping views through the C entry and the ordered reductions
through Rust. The [permutations](../tests/integration/loop_affine/words.vive)
share one loop body. Inspect the tiled transfer with
`vive loops core/tests/integration/loop_affine/words.vive permute`
or use `permute_last` to observe the final word.

For [channel scans](../tests/integration/channel_recurrences/rows.vive),
run `./dev check loops --test core/tests/integration/channel_recurrences/check.py`.
The outer loop may test the channel index before entering the body
(`for`) or after incrementing it (`repeat`). The inner loop may stop
when the sample index reaches its bound or continue while it is below
the bound. The client checks the linked workers and compares Reference
and C with independent scans in channel order. A refused step or a
read from a neighbouring channel keeps that order. A register passed
directly to the next sample must be invariant or have its own channel
state. The two-sample delay and the saved sample index exercise scalar
execution when that register has no vector state.

For loop-invariant code motion and induction-variable strength reduction,
run `./dev check loops --test core/tests/integration/loop_plans/motion.py`.
The same executable [checks three motion plans](../tests/integration/loop_plans/MotionRows.lean)
and supplies the observed status, cursor and result for each Reference
call. A [Rust caller](../tests/integration/loop_plans/motion.rs) checks
the generated C and Rust workers against those observations.

A comparison at the loop header can guard the initialization of cached
words. Without that guard, if every candidate for motion just scales an
index by the width of the next load or store, the planner leaves those
offsets in the loop. The native compiler can fold them into addresses
without keeping extra induction variables. For other unguarded motion
plans consisting of linear recurrences, C initializes the cached words
on entry from the occupied header words.
The original destinations change only when execution reaches their writes.
This keeps one loop body even when the first read or call can refuse.
For other unguarded plans, C runs the original first iteration and
initializes the cache when control returns to the header.

Use the [optimizer workflow](../tools/optimizer.md) to isolate a pass, compare emitted C or reduce a failure.

Measure the cost that matters to the change. The [range-planning harness](../../benchmarks/studies/core/range_planning/README.md) separates discovery, analysis, selection, rendering and complete Core export. Clang or rustc compilation has its own clock. The [native suite](../../benchmarks/README.md) measures execution of generated code. For original measurements and controls, see [loop unification](../../benchmarks/results/2026-11-03-unified-loops/README.md) and [typed maps and transfers](../../benchmarks/results/2026-11-03-typed-loop-bodies/README.md).
