-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Check
import Vive.Core.Reference.ByteOrigin.Access
import Vive.Core.Reference.ByteOrigin.Callbacks

/-!
# Byte descriptors at their actual uses

`ByteOrigin.certify` checks a source for every byte descriptor in a
read or transfer operand of the lowered graph. `Contains` follows
record fields, alternatives, references, initialized elements of
buffers and slices, occupied indexed cells and compaction contents.
`Within` specifies one region and a subinterval. The analysis tracks
argument positions, literal data, immutable octets, local loans and
unresolved positions. It checks the proposed propagation at every instruction
and worker continuation. Ending a loan marks its aliases unresolved
until their slots are cleared or replaced. A selected read must have
a resolved origin, including when the allocator reuses a region
number. `Position.origin` identifies the enclosing byte range.

The initial `Backing` condition covers every incoming descriptor,
including nested values and the graph's byte literals. The initial
vacancy set is in range, with an occupied last region when nonempty.
`Plan.prefix` and `Plan.reads` assume typed inputs and a serial provider
satisfying `Replies`. `Replies.contract` derives it from direct typed
provider contracts. `Replies.boundary` also admits an external driver
that calls its certified handler any finite number of times, interleaving
its own permitted edits. `Plan.visiting` proves valid reads inside the
handler when each borrowed callback argument is a subrange of a driver
input. `Plan.ordinary` and `Plan.unwind` use the hosted
runner and its typed respondent. The region claims of a suspended
caller remain available to its callee. Workers inherit their parent's
claims and track their own issuances independently.

`Reads` guarantees each selected interval fits its occupied region or
immutable image. `Reads.load` and
`Reads.store` give the exact effect and address of every lane of a
fitting byte field. `Interleaving.store_external` and
`Interleaving.Objects.write_external` require external backing on
every successful store. `Reads.textEq` covers both text arguments of a host
comparison. `Snapshot.prepared` covers the actual arguments after
window preflight. `Reads.objectView` scales the element count by the
layout size at creation of an object view.

`certifyPhysical` interprets each typed view at the element stride of
its declared layout. Its stronger initial condition on incoming typed
views is that the entire byte interval fits. `Plan.spans` and
`Snapshot.spans` follow these intervals through calls, projections,
worker results and loan retirement. `Spans.objectRead` gives the
physical addresses and the result of decoding the selected element.
`Spans.objectWrite` bounds the write to its scalar members, preserving
alignment gaps and trailing padding. `Spans.objectProject` locates the
returned subrange in the selected element and specifies the parent
representation check. `Session.transferred` and `Snapshot.transferred`
prove backing at the callee’s stride after frame placement.

`Plan.provider` and `Snapshot.restored` recover a `Returned` relation
on either ordinary exit. For external regions, `Returned.source`
identifies literal backing or an enclosing input descriptor. `Returned.declared`
relates a declared loan to its original position or an incoming
argument associated with one of its named sources. For an initially
vacant result, `Returned.linked` follows already borrowed parameters
to their named sources when their incoming intervals satisfy the
declared relation. The only other case is `HeldResult` for a plain byte
result naming a shared storage input. `Held.backing` bounds its range
in the immutable image. The separate loan check tracks the named input
through projections. `Returned.backed` covers both kinds of storage.
-/
