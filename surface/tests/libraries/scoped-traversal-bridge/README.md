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

The fallible bridge tape records the index supplied by the traversal host, not
what the visitor receives. That visitor uses `logical & 15`, so final bytes do not
distinguish every wrong index: passing 0 at slot 16 produces the same byte as
passing 16. The retained holdout tapes match all 8,195 host visits and the
launch counts in both call modes; that verifies the existing bridge observer,
not the public selector's argument routing.

Add `--index-control` to the replay command above and choose a fresh output
directory. This runs a separate [checked visitor](index-visitor.vive): on
each one-byte loan it stores 42 and returns the logical argument unchanged.
The native oracle compares that returned word against the physical slot
number **after the join**, independently of the store and host-recorded
index. A second build changes just the argument passed at the call to zero.
Its bytes, canaries, visit counts, host indices and worker outcomes must
still match, while its returned word must differ at every nonzero index.

On Linux at base `65aee0f91`, using prebuilt tools from checkout
`c2e0c8910`, the runner exited 0: 42 command exits 0, three expected Rust
refusals at exit 1 and one expected Surface refusal at exit 2. Inline and
shared modes each passed seven direct Reference calls, including the maximum
word, and five native cases. Across both modes the unmodified bridge observed
49,180 visits; eight mutant runs isolated 49,172 wrong arguments. The three
8,195-cell cases in each mode observed 3/3, 1/0 and 3/1 attempted/started
workers respectively. This qualifies the private bridge observer, not a
current compiler build or a Surface selector for a public writable Plan.
[#75](https://github.com/vive-code-lang/vive/issues/75) still needs an agreed
admission point and the same argument check through that interface.

Restore the [index and default/holdout observations](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/traversal-index-20261212.tar.gz)
with `python3 scripts/artifacts.py restore traversal-index --from release`.
Inspect `.runs["final-index"]` in `traversal-index.json` for command exits,
Reference rows, visits and detected zero-argument mismatches.

### Choosing a public admission point

The owners of [#75](https://github.com/vive-code-lang/vive/issues/75) have
a concrete choice: port the retained standalone `traverse data with mark;`
prototype, select another interface, or defer public admission. The prototype
is narrower than a general total callback: it checks one private visitor
that stores a literal at cell zero and returns the original full-word index.
The caller supplies one incoming `edit Bytes` span and explicit spawn
authority. A launch that starts neither child may fall back to serial; a
joined worker refusal must not repeat any writes.

For a port, observe the argument **at visitor entry**. The prototype drops
the visitor's return, so the private bridge's returned-word oracle cannot
be copied into the public caller. The retained prototype uses an `-O0`
debugger tape of offset, extent, argument and worker identity. Keep the zero
and 8-bit truncation mutants, including indices above 255. At `-O2`, final
bytes and launch counts alone do not establish exact argument delivery.

At integration base `0bc0789439`, `git diff <commit>^ <commit> | git apply
--check` exited 0 for the retained comparator `bebdb86e5` and 1 for the
selector `1a7745fa1`. The latter patch no longer matches the Surface parser,
admission, lowering and specification files. This is a patch applicability
check, not a compiler run. Recover the preserved objects if needed, agree
on the public profile first, then port it against the current frontend and
regenerate the paired specifications. Do not apply the old editions or
count the private bridge as a public-selector pass.

## Rewriting bytes, not just observing indices

The [indexed rewrite](indexed-rewrite/rewrite.vive) masks a byte with the
low two bytes of its logical index: `byte ^ low ^ high`. Running it again
with the same index restores the original. This is reversible byte
processing, not encryption or a unique encoding of a full-word index.

* **Serial Surface:** `rewrite` loops over the span and calls `visit` on a
  one-byte subspan. Starting at logical origin 253, the entire first
  result must be `[253, 1, 85, 84, 17, 131, 252, 4]`. The checker then
  supplies the *observed* bytes to the inverse, on both Reference and
  native. At index 256, direct Reference calls map 85 to 84 and 255 to 254.
* **Private bridge:** the generated Rust traversal supplies offsets; the
  host adds origin 253 and calls the exported Surface `visit`. With four
  CPUs the 4,099-byte slice splits into 2,050 and 2,049 cells. The
  [packet](indexed-rewrite/cases.json) fixes literal input/output pairs at
  indices 255 and 256, either side of the cut, and the last byte. A separate
  byte-division oracle checks the full intermediate tape. The inverse must
  restore every byte. Each pass has fresh worker counters; the host checks
  one callback per cell, both result words and unvisited guard cells. Both
  passes run with ordinary launches, root refusal, and one worker started
  before nested refusals.
* **Negative controls:** on that last launch history, pass either zero or
  the low eight bits to the visitor, or compile a visitor that ignores
  the loaded byte. Compare the actual first pass with the same normal
  oracle. The two index faults must still restore the original bytes on
  their second pass: checking the round trip alone would miss them.

Run this experiment independently of the earlier constant-store study.
Use the same Linux prerequisites and a fresh scratch directory:

```sh
python3 -B surface/tests/libraries/scoped-traversal-bridge/indexed-rewrite/check.py \
  --tools-core /path/to/prebuilt/core --lake /path/to/lake \
  --output /tmp/vive-indexed-rewrite
```

`report.json` records both call modes, stage exits, command lines, source
and tool digests, worker counts and per-control mismatch counts. Each
native stdout is a binary byte tape including its four guards. This is
not a public Surface selector for a writable Plan; that decision remains
with [#75](https://github.com/vive-code-lang/vive/issues/75).

At source base `9f387a513f`, the corrected replay exited 0 (69 subprocesses
at exit 0, 20 Reference observations, 26 native passes). It used the
prebuilt tools in checkout `c2e0c8910`, Lean 4.19.0, Clang 18.1.8 and
rustc 1.87.0; it did not rebuild the current compiler. Both call modes
observed worker attempts/starts of 3/3, 1/0 and 3/1 on both passes. In
each mode the zero, truncated and ignored-prior controls disagreed with
the normal intermediate tape at 4,083, 4,096 and 3,586 slots respectively.
Both wrong-index round trips nevertheless restored all 4,099 bytes.
The initial replay exited 1 at the first native export: the requested C
symbol lacked the required `vive_` prefix. No native run completed on that
attempt.

For a shipped-compiler comparison, add `--wheel-compiler "$compiler"` and
choose a fresh output directory. That executable performs Surface and Core
admission and C export. The specified Lean checkout still supplies the
Reference observer's imports and the scoped Rust host renderer in **both**
treatments. This isolates a compiler change; it is not a rebuild of the
entire host stack at the wheel revision.

On the Linux wheel from `5381906282`, and separately on the checkout tools
above, all 69 commands exited 0. All 26 native byte tapes, launch counts,
and 20 Reference observations agreed across treatments, including the
three one-pass mismatch counts. This exercises the private visitor bridge;
it changes no public traversal rule.

The renderer output was also checked against current source rather than
assuming that an older `.olean` still emits the same host. From `core/`,
with the pinned Lean 4.19.0 `lean` on PATH, a new empty scratch directory
`$obj`, and `$run` pointing to the wheel treatment's output:

```sh
export LEAN_PATH="$obj"
mkdir -p "$obj/Vive/Memory"
for module in Vive/Memory/Syntax Vive/Memory/Check Vive/Memory/Runtime \
              Vive/Memory/Spans Vive/Memory/Events Vive/ScopedTraversal; do
  lean -o "$obj/$module.olean" "$module.lean" || exit 1
done
lean --run bench/defradb-slices/Emit.lean > "$obj/generated.rs" &&
  cmp "$obj/generated.rs" "$run/generated.rs"
```

The current plan compiled and the two generated Rust files matched exactly
(SHA-256 `085535039e810b90b30984b32b6d740d8fcd0ee1318997fced83370480527aa1`).
This comparison covers this renderer and plan, not the whole compiler.

## Try the saved selector on an authored subwindow (#75)

This [opt-in trial](../../concurrency/traversal-selector-trial/window.vive)
uses the actual saved Surface selector from `1a7745fa15`, not the Rust
bridge above. It is **not syntax in the current Surface edition**. The public
`run` lends its interior window to `walk`, which writes `traverse data with
mark;`. `mark` is a private, effect-free named function: store one literal
byte at cell zero, then return the unmodified full-word index. The public
caller needs `spawn`; it reads its two guard bytes after the call. The
original input of *this traversal* starts at public offset 1, so the visitor
for public offset 257 must receive index 256, not 257 or zero.

**Two separate replays.** The [admission client](../../concurrency/traversal-selector-trial/admit.py)
requires the candidate frontend. It checks source, emits the public `run`
with shared calls, compares the exact retained Core, checks the source map,
and checks six [located refusals](../../concurrency/traversal-selector-trial/admission.json).
The [execution client](../../concurrency/traversal-selector-trial/execute.py)
needs no candidate frontend. It feeds those [emitted bytes](../../concurrency/traversal-selector-trial/emitted.vive)
to the Core checker, Reference and C exporter. Neither client substitutes
its own parser, lowering or scheduler.

```sh
t=surface/tests/concurrency/traversal-selector-trial
python3 -B "$t/execute.py" --tools-core "$PREBUILT_CORE" --lean "$LEAN" \
  --output "$SCRATCH/execution"
python3 -B "$t/admit.py" --candidate "$CANDIDATE_SURFACE_COMPILER" \
  --output "$SCRATCH/admission"
```

Use fresh output paths; the Linux execution needs pthreads, Clang and GDB
with Python. To obtain the candidate frontend without relying on an
unpublished Git object, apply the [compiler-only patch](../../concurrency/traversal-selector-trial/candidate.patch)
in a **separate** checkout of `c2e0c8910151b1bd934efecb9de934e23c58c984`.
The restored `core/Vive` tree ID is `5c3ebc76c937173dccb2202d0efc89acea6fd191`.
Build only `surfaceCompiler` there with the pinned Lean 4.19.0 when space
permits. For this trial 558 imports of that `SurfaceMain` were elaborated in
tmpfs and `lean --run` ran its real CLI with `POSIXLY_CORRECT=1`; old cached
Surface imports alone lacked `RecordShapes.project`. The Core execution
tools were prebuilt, not taken to be fresh builds of that checkout.

The [Linux receipt](../../concurrency/traversal-selector-trial/qualification.json)
covers 14 Reference outcomes and 28 native outcomes (`-O0`, `-O2`).
At `-O0` the debugger observed 799 visitor entries across 14 unordered
tapes. A low-eight-bit **Core** mutant kept bytes and result 343 on the
261-byte public input, but three actual indices were wrong. A second Core
mutant let the right worker write once and then fail on the seven-byte
input: three visits, one join, retained writes, no retry, output sentinel
777 untouched. On actual `pthread_create` refusal the same mutant instead
made five foreground visits, no child start, and returned 417. Core mutants
are not admitted Surface visitors.

**Development direction:** keep this named-total selector as the bounded
port target. The standalone prior-byte/index rewrite and the write-then-`Err`
visitor can each be exported as ordinary functions, but the candidate
refuses both as traversal visitors at `mark` (`S_TRAVERSAL`, 11:24).
Duplicating the same writable actual at a call, storing a window, passing
a read-only root and omitting `spawn` are separate refusals. Do not widen
this rule to `Result` visitors, captures, imports, arbitrary loop bodies or
nested splits. Neither the archived nor current trial changes VC-014 or
the Plan theorem.

## Current-source opt-in port

The [port](../../concurrency/traversal-selector-trial/current.patch) applies
to `5fd3d4ef159cb86bcb60736e70474ad723a0ea31`, not the archived base
above. The standalone driver requires `--experimental-one-join`. Without
the flag the candidate locates `S_TRAVERSAL` at `traverse`; the unchanged
Linux shipping compiler from `5381906282` instead reports `S_SYNTAX`.
`traverse` remains an ordinary binding name with either flag setting.
The [package control](../../concurrency/traversal-selector-trial/PackageGate.lean)
calls the same pipeline as package preparation without granting the feature.

In a separate checkout at that base, set `t` to the absolute path of the
trial directory **from the revision containing the experiment** and set
`SCRATCH` to a fresh directory. With the pinned Lean toolchain:

```sh
git apply --check "$t/current.patch" && git apply "$t/current.patch"
(cd core && lake build surfaceCompiler nativeC vive)
c="$PWD/core"
python3 -B "$t/admit.py" --current-port --candidate "$c/.lake/build/bin/surfaceCompiler" \
  --output "$SCRATCH/admission"
(cd core && lake env lean --run "$t/PackageGate.lean" "$t/window.vive")
for mode in shared inline; do
  python3 -B "$t/execute.py" --program "$SCRATCH/admission/$mode.vive" \
    --tools-core "$c" --lean "$(command -v lean)" --cc clang-18 \
    --output "$SCRATCH/run-$mode" || exit 1
done
```

The [current receipt](../../concurrency/traversal-selector-trial/current-qualification.json)
used fresh Lean imports and the real interpreted driver instead of linked
executables. Sixteen admission commands matched, including nine located
refusals. Against each newly emitted Core product, 14 Reference and 28
native observations matched; GDB recorded 799 incoming visitor calls per
product. Both narrowed-index mutants produced three wrong indices despite
correct bytes. Native refusal tests ran as an ordinary Linux user; root
in a single-UID build namespace cannot switch to `nobody` for that control.
This qualifies the opt-in experiment, not its cost or its adoption.

### Does the literal visitor fit a real descending-key encoder?

No for DefraDB's [`encode_bytes_descending`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/encoding/bytes.rs#L35-L42).
Even an empty payload has two distinct terminator bytes. Keeping the
prefix intact, the encoder must change `00 01` to `ff fe`. No single
constant store can do both. The callback needs the old byte, not the index.

The [applicability test](../../concurrency/traversal-selector-trial/descending.py)
compiles the pinned stock encoder functions and constants, not a rewritten
codec. Five ascending/descending pairs cover an empty payload, escaping,
`ff`, mixed bytes and all byte values. A nonempty prefix and the marker are
checked separately from the transformed tail. The complement body exports
as an ordinary Surface callback but the candidate rejects it as a traversal
visitor at `mark`. Reproduce with the current candidate described above:

```sh
python3 -B "$t/descending.py" --rust-source "$DEFRADB_RS_GIT" \
  --candidate "$c/.lake/build/bin/surfaceCompiler"
```

The [size and scheduling study](../../../../benchmarks/results/2026-12-12-descending-keys/README.md)
ran the serial complement and a real split on complete string-index
populations. Keep one field serial. Parallel bulk index creation is a
separate question; this caller does not justify promoting the selector.
