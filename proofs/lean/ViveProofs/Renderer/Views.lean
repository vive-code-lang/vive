-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Ordered
import ViveProofs.Renderer.Ordered.Span
import ViveProofs.Renderer.Ordered.Trips
import ViveProofs.Renderer.Views.Positions
import ViveProofs.Renderer.Views.Mapping.Native
import ViveProofs.Renderer.Views.Rectangle.Addresses
import ViveProofs.Renderer.Views.Search
import ViveProofs.Renderer.Views.Access
import ViveProofs.Renderer.Views.ABI.Linked
import ViveProofs.Renderer.Views.Tiling.Visits
import ViveProofs.Renderer.Views.Paint
import ViveProofs.Renderer.Views.Scan.Order
import ViveProofs.Renderer.Views.Forever
import ViveProofs.Renderer.Views.Document
import ViveProofs.Renderer.Views.Providers.Arithmetic
import ViveProofs.Renderer.Views.Region.Linked
import ViveProofs.Renderer.Views.Region.Ordered.Semantics
import ViveProofs.Renderer.Views.Region.Ordered.Directives
import ViveProofs.Renderer.Views.Services.UTF8
import ViveProofs.Renderer.Views.Services.Edits
import ViveProofs.Renderer.Views.Services.Comparison
import ViveProofs.Renderer.Views.Services.RoundTrip

/-! # Byte views in emitted C

    `certify` reads the preflight of a public function, including direct
    and cached range guards. Adjacent result pointers in ascending
    or descending order can be checked as one combined interval.
    [Helper linkage](Views/Preflight.lean)
    identifies the exact mathematical address and overlap conditions.

    `inspect` follows the actual calls through a closed group of
    mixed word and byte workers. It supports scalar arithmetic,
    branches, length reads, guarded or proven in-bounds fields in all
    11 byte layouts, whole operands and scoped windows.
    A single masked assignment can implement two literal arms of a
    comparison. The optimizer replays the chosen arm to its join,
    and the word proof evaluates the parsed C mask. A [word move](Views/Group/Scalars.lean)
    transfers the source value and vacates its logical slot.
    [Demand validation](../Optimization/BitDemand.lean) checks each shortened
    read against the bits observed across both local and call exits.
    The call parser interprets
    `VV_LITERAL` and `vv_arg_address` as a C compound literal and
    its address. [ABI.linked_source_iff](Views/ABI/Linked.lean)
    obtains those macro definitions and the native word conversions
    from the active runtime header. The typed [worker group](Views/Group/Execution.lean)
    matches every Reference fuel budget. Recursion, omitted prefix
    checks, empty windows and either return edge use the original
    array objects. [Range dispatch](Views/Group/Dispatch.lean)
    reads each entry test and follows the selected worker, using
    its tested bounds to justify unchecked accesses on backedges.
    [Lexical loop scopes](Views/Forever.lean) connect every
    `continue` to its enclosing unconditional loop. The source
    validation follows the physical label used by each call and
    its status-dependent destinations throughout those loops.
    [Inside a worker](Views/Group/Bounded.lean), comparisons of the
    remaining trips with the remaining bytes establish the exact
    extent assumptions for a bounded copy. Every incoming edge
    must supply the assumptions used by its destination. An
    [ordered copy](Views/Group/Capacity.lean) can also check the
    space available after an offset for a positive byte stride.
    A later domain refusal retains the bytes already written.
    The [ordered copy theorem](Copying/Ordered.lean) links the runtime
    helper to forward or descending snapshots of whole elements.
    Overlapping copies observe writes made by earlier iterations.
    The [allocation correspondence](Copying/Allocations.lean) identifies
    flat addresses with live array cells. For a [guarded scan](Views/Group/Relocate.lean),
    the two span checks cover the full traversal. A fitted copy
    runs all but the last lane in the helper, then reloads its
    final sample from the resulting heap. The remaining labels
    give the same caller-visible words as the ordinary scan.
    A [memmove branch](Views/Group/Memmove.lean) tests for
    a direction that preserves all future reads. Its saved byte
    equals the last sample of the ordinary traversal.
    For an [interchanged or tiled rectangle](Views/Group/Rectangle.lean),
    the [clipped tile intervals](Views/Rectangle/Order.lean) give a
    permutation of the original row-major points. The preheader
    proves each [access bound](Views/Rectangle/Bounds.lean), separates
    the input and output ranges, and gives distinct destinations
    to distinct points. The [heap edits](Views/Rectangle/Heap.lean)
    commute while every load still reads the original input byte.
    For a placement assigning distinct representable addresses to
    live bytes, the [runtime overlap test](Views/Rectangle/Addresses.lean)
    decides whether the two nonempty ranges share a byte.
    Both orders finish at the same [corner](Views/Rectangle/Last.lean).
    The [replay theorem](Views/Rectangle/Scheduled.lean) consequently
    recovers the full frame, including the last sample, at the same
    residual label cost.
    An [affine column loop](Views/Group/Affine.lean) captures its
    count and tests the available byte extent at entry. The
    [bound proof](Views/Affine/Bounds.lean) covers every column
    at its origin plus a displacement and a scaled column index,
    including groups of columns that share an input. Its
    [passage](Views/Affine/Walk.lean) accounts for each residual
    label, nested helper call and early refusal, with exact slots
    and heap at the exit.
    The [runtime count theorem](Ordered/Trips.lean) covers all six
    comparison operators with signed strides, displacements and
    post-tests. It identifies the first failed comparison and the
    value written to the output pointer even on a late rejection.
    The [runtime span theorem](Ordered/Span.lean) reads the actual
    signed-offset and strided-span helpers from the supplied header.
    Acceptance establishes an in-bounds window at every lap of
    the optimizer's span, including descending and stationary
    accesses. The exact criterion accounts for the multiplication
    checked before an offset is applied.
    The [bulk fill model](Views/Paint.lean) reads the conditional
    `memset` and the following counter update. A completed fill
    writes the captured byte at every address of the selected
    interval in the original allocation. Its [correspondence with
    the fallback](Views/Paint/Machine.lean) uses a private cursor
    during the bulk operation. Both routes complete with the same
    worker slots and shared bytes.
    An [element map](Views/Mapping/Trace.lean) combines a packed
    read, a scalar helper call and a packed store. The guard
    establishes the input count and output capacity. The scalar
    labels produce the same bytes in either byte order, including
    writes that precede a helper or value-range refusal. Each
    [nested call](Views/Mapping/Kernel.lean) follows the selected
    definition, including guarded table reads and a
    [literal-counted loop](Views/Mapping/Fixed.lean) with its own
    private counter.
    [Known word facts](Views/Mapping/Bound.lean) propagate the
    field width and preheader constraints through the actual C
    helper to justify omitted result checks and narrow shifts.
    A zero XOR mask makes the helper an identity. The selected
    [shortcut](Views/Mapping/Replay.lean) converts each element to
    the destination byte order or copies a disjoint byte range.
    A shift aligned to a byte boundary within the input width
    [selects one lane](Views/Mapping/Lane.lean) directly. Its
    physical index accounts for the source byte order.
    A helper can also [compare two ranges](Views/Scan/Order.lean)
    with `memcmp`. Its first unequal unsigned byte pair determines
    the sign, and the enclosing caller receives the same parameter
    prefix after the helper's automatic slots go out of scope.
    [Fused multiplication](Views/Group/Products.lean) retains the
    full product between its two assignment steps. The two fields
    agree with both implementations in the supplied runtime header.
    Each completed worker returns the exact shared
    heap and public slots. An empty view can carry a null pointer.

    The [standard byte edits](Views/Services/Edits.lean) prove
    that fill and reverse return the supplied length, including
    zero, and specify the entire memory at worker return. A fill
    value above 255 is rejected before any write. The
    [comparison services](Views/Services/Comparison.lean) give the
    unsigned lexicographic and equality results for two read-only
    views of the incoming memory. In each case `Delivered`
    includes the subsequent public output publication.

    `Artifact.source_to_c` and `Artifact.c_to_source` transfer a
    completed invocation in either direction between the original
    graph and the parsed C worker. The optimizer can change its
    instruction count. Inputs relate the logical frame to the actual
    scalar values and array-backed byte descriptors.

    [Target profiles](Views/ABI/Profile.lean) take the original
    export and recover decisions of nested speed directives from
    the actual macro environment. The byte-order alternatives and
    function attributes retain their original control groups.
    `Document.Call.configured_iff` relates the selected definition
    to the same lexical source. Pass `profile := some false` for
    size optimization or disabled optimization, and `some true`
    for speed optimization. A [counted loop](Views/Counted/Machine.lean)
    keeps the original statement labels, lap count and cached
    product. Its header test is equivalent to the selected index
    comparison, and each cached load equals the product at that
    index. For a [tiled row](Views/Tiling/Visits.lean), the nested
    loops visit exactly the consecutive columns. Both the final
    short tile and the assignment of the outer limit preserve the
    expected index. [Guarded entries](Views/Group/Preheader.lean)
    evaluate the parsed trip calculation, span checks, and scalar
    comparisons with a private lap counter. The reader verifies both
    possible target labels at the same source instruction. A
    successful preheader starts an [ordinal proof](Views/Ordinal/Activation.lean)
    for its copy. The ordinal counts returns to the source head.
    A modular affine recurrence identifies the precise byte offset
    at each [reached access](Views/Ordinal/Access.lean), and the
    span check bounds the complete field. An early exit ends the
    captured path. Each re-entry captures fresh operands. A
    [hoisted flag](Views/Hoisted/Transition.lean) stores the
    preheader result for individual accesses within the original
    loop. A true flag proves the full span is accessible at the
    current ordinal. A false flag selects the ordinary bounds
    test. Stored values retain their independent width checks. For a
    [loop with private C objects](Views/Iteration/Opening.lean),
    the proof tracks its lap, bound and cached words through
    nested calls and increments. [Captured expressions](Views/Iteration/Formula.lean)
    include invariant bitwise operations, shifts and products.
    A comparison of a word to a literal in the guard can specialize
    its initial value. The source's own backedges can supply the
    increments, which are then checked on every edge. The [clock test](Views/Iteration/Clock.lean)
    has the source comparison’s exact polarity. Each private
    [reload](Views/Iteration/Reload.lean) equals the ordinary word
    or byte offset it replaces, including modular arithmetic.

    A [byte-search prelude](Views/Group/Seeking.lean) may skip
    a prefix of nonmatching bytes using `memchr` or an explicit
    predicate. The [distance lemma](Views/Seeking/Library.lean)
    characterizes the first match and full-width needle. Each
    skipped byte follows the actual scalar labels to a backedge
    where the remaining distance shrinks by one. The first
    stopping byte and lengths beyond the view continue through
    the ordinary loop.

    A [fitted copy](Views/Group/SpanCopy.lean) clamps the lane
    count to the loop bound and both available windows. Its
    [ordered helper](Views/SpanCopy/Link.lean) reads earlier
    writes when the spans overlap. It leaves one fitted byte
    for the [scalar path](Views/SpanCopy/Replay.lean), which
    restores the addressed and sampled scratch values before
    the next test. A later refusal retains the copied prefix.

    [Speculative scans](Views/Lanes/Execution.lean) read a capped
    group of bytes and test predicates over each byte. The capacity
    proof covers every speculative read, even past the first failed
    predicate. A committed group replays exactly the physical scalar
    path, including its private last-byte and cursor assignments.
    A failed group resumes at the scalar head with its entry slots.
    [Reduction arithmetic](Views/Lanes/Arithmetic.lean) interprets
    each partial update with the C integer promotions and assignment
    conversion. XOR stays within one byte. Summing into a 16- or
    32-bit partial preserves every carry when the maximum group
    length times 255 fits the destination. A 64-bit accumulator
    wraps at the source word modulus.

    [Loop motion](Views/Group/Motion.lean) follows the private word
    declarations of each physical traversal. A batch establishes
    equations between cached words and ordinary objects. The proof
    updates affine offsets when a base or its cache advances, and
    carries equations through assignments and nested calls. Each
    reload computes the source instruction's required expression.
    A peeled loop enters through its first physical lap and
    initializes the private cells at the backedge. For an object
    narrowed to 32 bits, the reached assignment proves that the
    value fits, so a later reload may widen that object exactly.
    The public wrapper proofs include these traversals under the
    selected optimization profile.

    [Public ABI](Views/ABI.lean) follows the parsed guards and
    worker through return. Source and C admit the same completed
    observations, accounting for publication into each word result
    object or into a returned structure. A refusal retains the
    worker's final byte heap and the caller's old word results.
    [The source-file theorem](Views/Document.lean) connects this ABI
    to the lexical interpreter, including the original operand order,
    result packet and final bytes. `Document.Call.continues_iff`
    relates an invocation with no finite result to continued execution
    for every C budget.
    [Provider contracts](Views/Access.lean) identify the length,
    load, store and write-then-refuse effects of the supplied
    mutable-byte library for arbitrary admitted inputs.
    [UTF-8 validation](Views/Services/UTF8.lean) returns the length
    of the longest complete Unicode scalar prefix and identifies the
    first malformed or truncated encoding in the original C view.
    [Field codecs](Views/Services/RoundTrip.lean) prove both
    round trips through consecutive public function calls on the
    resulting host heap, even across different publication modes.
    The [replay](../../checks/ViewServices.lean) obtains the reader and
    writer certificates for std.be and both profiles of std.le
    in both publication modes. -/
