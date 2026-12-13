# Resources inside an iteration

The [reader](reader.vive) opens a new handle on each iteration. It installs
a refusal handler while the handle is live, then stops that handler before
calling the consuming close. A later error cannot close the same handle
again. `report` keeps both errors if reading and closing fail. `run` returns
the read error in that case.

```sh
./dev build nativeC collectionCases surfaceCompiler
python3 -m unittest surface.tests.component.test_iteration_local_owners surface.tests.component.test_iteration_local_outcomes
```

The tests replay the [reader cases](CASES.json) and
[report cases](../iteration-local-outcomes/CASES.json) with counted, repeated,
nested and unrolled bodies. Reference runs a finite model. Native code
uses the [handle provider](provider.vive), [C actor](actor.c) and
[observation entry points](observe.vive). The hosts check the handle
identities and output canaries.

## Transfer the owner within an iteration

The [reader transition](../iteration-local-transitions/reader.vive) computes
the next request while the original handle is live. Its
[provider](../iteration-local-transitions/provider.vive) can retain the reader
on both exits or take it and return it inside a stored `ReaderStep`. Only the
stored producer maps a successful read of kind 1 to `End`. The tests select
each producer and check which handle comes back.

The [writer](../iteration-local-phases/writer.vive) gets the same clean owner
back if queuing fails. A successful queue transfers a dirty owner to
`flush_outcome`. Its [returned state](../iteration-local-phases/provider.vive)
determines which terminal to call. For example, passing `next` from
`NoReceipt` to `discard_dirty` reports `'next': expected Dirty, found Uncertain`.
If a selected error code is out of range,
the refusal handler still releases the owner for that phase.

```sh
python3 -m unittest surface.tests.component.test_iteration_local_transitions surface.tests.component.test_iteration_local_phases
```

These tests compare [reader events](../iteration-local-transitions/CASES.json)
and [writer events and final states](../iteration-local-phases/CASES.json)
with independent scripts. The actors model handles in memory.

## Earlier admission study

The following notes describe the [draft sources](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/resources/iteration-local-owners).

S-OWNER-013 admits a direct acquisition match in an outermost count or while
body. Every ordinary back, break, continue and return edge settles its selected
owner. Modeled traps use the existing selected-owner cleanup. This initial scope
has one standalone private family, scalar/scalar-Result boundaries and no incoming
or carried owner; headers, acquiring helpers, nested bodies, named Report outputs,
using/pending/stored and imported/public profiles retain their prior restrictions.

The [frozen packet](CONTRACT.md) predates implementation. Its nine contexts compare
count/while bodies with a finite unrolled control. Native callbacks record exact
handle identities, operation order, calls and live handles; two Result words,
unchanged trap sentinels and three canaries are observed. The new controlled actor
supports successive opens; the retained real-file observer's one-open limit is
preserved. Reference uses a pure indexed script and observes publication/held0.

Corrected toolsc04400e97 build all five tools. The first76-method run failed only
because the value-mode negative expected the wrong diagnostic category; test-only
76c9108d3 accepts its exact checked S_LIBRARY refusal. Corrected76 methods pass.
Receiver41100bd28 passes308 expected statuses (302success/six trust refusals),
54 Reference/108 native observations over nine contexts and both call modes/O0/O2.
Actual cyclic Core admission precedes execution. Twelve executables were retired
(270336 allocated bytes). [Verified immutable evidence](../../../../docs/research/results/iteration-local-owners-linux-20261117.json)
retains original and corrected attempts separately.

The initial checker compile was interrupted after215.512s with large memory
growth. Synthetic prefix controls localized that growth to the new Option guard
helper; noinline factoring alone did not resolve it. Explicit early returns
preserve the admission predicates. After two record-layout syntax corrections,
the complete module compiled under the bounded observer in6.229s and the full
five-tool build completed in54.995s. These are development observations, not a
language/compiler benchmark or evidence of a universal optimizer defect.

Repetitions are not additional independent histories. This finite test actor
establishes no real-file, OS/allocator, termination, native theorem, fresh full
suite or complete agent-task cost guarantee. The separate additive nested-body
refusal and original Report/header/helper controls remain intact.
