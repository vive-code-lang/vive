# Checked traversal with a Surface byte callback

The [existing Core renderer](../../../../core/bench/defradb-slices/Emit.lean)
generates the Rust traversal from a writable `Vive.ScopedTraversal.Plan`.
The fixture's Rust host lends a single initialized byte to the admitted
[Surface visitor](visitor.vive) through its exported C pointer ABI. The
host records one visit, its original logical index, both result words and
the final byte on each physical slot. Boundary canaries remain outside the
traversed slice. A Surface caller that selects a checked Plan remains open
under [issue #75](https://github.com/vive-code-lang/vive/issues/75).

## Cases

The independently specified [case packet](CASES.json) covers an empty slice,
a short serial traversal, a callback store refusal, and an uneven traversal
of 8,195 cells. The uneven slice runs with ordinary worker creation, root
launch refusal and one successful worker creation followed by refusals.
The existing Linux pthread wrapper observes actual create attempts and
successes. Rust records each slot independently of scheduling order.

The [additive holdout](HOLDOUT.json) combines a single successful launch
followed by two launch refusals with three callback store refusals. At
slots 4,097 and 4,098 on either side of the first split, and at slot 8,194,
the visitor retains the original byte and returns `Err(7)`. Three
neighboring stores reach 255 and succeed. Every slot is still visited once.

The visitor's `Err(7)` retains the original byte at that slot. The host
records the error and visits the remaining cells. The existing serial
Surface [stop-on-error composition](../scoped-byte-traversal/README.md)
has a separate completed-prefix contract. A future Plan binding that
supports early termination needs its own callback outcome policy.

## Replay

Use the pinned Lean 4.19.0 toolchain, a Core checkout with built tools,
Rust, Clang, and four available Linux CPUs.

```sh
python3 -B surface/tests/libraries/scoped-traversal-bridge/check.py \
  --tools-core /path/to/prebuilt/core --lake /path/to/lake \
  --output /tmp/vive-scoped-traversal-replay
```

The replay records the exact fixture and executable hashes. The observed
run reused prebuilt compiler binaries from the checkout at `6efd7d1e1`.
It checked the callback on Reference in both call modes and ran all six
native histories in each mode with Clang 18.1.8 and rustc 1.87.0.
The 16 Reference callback observations and 49,186 native callback
observations passed. The Rust readonly, overlap and escape controls exited
1 with their expected diagnostics. The readonly Core Plan query exited 0
and returned false. The readonly Surface mutation exited 2 with
`S_VIEW`. Reference here executes the compiled byte callback.

The replay with the holdout reused the same tools and exited 0. It observed
28 Reference callbacks and 65,576 native visits across the 14 native runs.
All 40 subprocesses returned their expected status. Both call modes
observed three create attempts and one successful launch in the holdout.
The [retained holdout receipts](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-traversal-holdout-20261124.tar.gz)
preserve both full event tapes, Reference outputs and the exact tool hashes.

```sh
python3 scripts/artifacts.py restore surface-traversal-holdout --from release
```

An early native link attempt exited 1 because the worker wrapper was
included after an object from libgcc that defines the same symbol. The
working link uses the same static archive placement as the maintained Core
spawn-refusal check. A separate admitted native mutation passed logical
index zero to the visitor at every slot. Its host-recorded indices still
matched and its final bytes differed from the frozen short case.

## Index observation for the public Plan selector

The bridge tape records the index supplied by the traversal host, not what
the visitor receives. The visitor uses `logical & 15`, so final bytes do not
distinguish every wrong index: passing 0 at slot 16 produces the same byte as
passing 16. The retained holdout tapes match all 8,195 host visits and the
launch counts in both call modes; that verifies the existing bridge observer,
not the public selector's argument routing.

For [#75](https://github.com/vive-code-lang/vive/issues/75), check the exact
logical argument at the checked visitor boundary independently of the final
bytes. Keep the original indices across the uneven split and both launch
refusal paths; check once-per-slot visitation, boundary canaries and parent
access after the join. Use a total visitor whose store does not depend on the
index so an admitted zero-index mutation can keep the final bytes unchanged
but must fail the argument check. Keep the existing fallible visitor and
its refusal cases as separate bridge controls. This is a qualification plan,
not a new admission or execution result.
