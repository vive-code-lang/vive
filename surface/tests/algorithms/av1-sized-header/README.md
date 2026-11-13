# Provider-free AV1 sized headers

The [Surface program](source.vive) reads the header and decodes the variable-width
size itself. `header` returns `Err` for malformed format or `Ok(span,payload,kind)`
for a valid declared span. For example, the bytes `0a 03` describe a five-byte
OBU with a three-byte payload and kind one, even though only the two header
bytes are present. A reversed or out-of-range `window` traps before publishing
an outcome.

Both public API replies, including fingerprints, are byte-identical to those
of the [earlier provider-backed client](../../libraries/borrowed-bytes/av1/program.vive)
for the selected entries. The normal Source dependency view contains only
`header` for the header entry and `window` plus `header` for the window entry.
No provider declaration, compiler feature, Core ABI or FFmpeg packet bridge
change was required.

## Darwin qualification

The [contract](CONTRACT.md) and [closed public schemas](APIS.json) were
published at `e219cbdb7` before implementation. On Apple M5 Max, the original
Core controls and both Source call modes passed each group below. Native used
Apple Clang 21 O0/O3, and the reference machine used Lean 4.19.

| Original inputs, per route | Rows | Valid header | Tagged format refusal | Unpublished trap |
|---|---:|---:|---:|---:|
| Header tape | 4,381 | 1,574 | 2,807 | 0 |
| Separate literal headers | 24 | 16 | 8 | 0 |
| Half-open windows | 12 | 3 | 4 | 5 |

Across the three routes these inputs produced 13,251 Reference and 26,502
native observations. Each call checked every result word and the backing bytes.
Native windows also checked the prefix/suffix canaries and each of four
distinct output sentinels on a trap. The Reference reader checked fault,
allocation and ownership observations. The original tape's accepted headers
used one to three size groups. The separate literal cases reached five and
eight, including the maximum total span and an eighth continuation bit.
The first Source draft used a full-width domain as a counted loop bound.
The frontend rejected it. The corrected loop uses the actual group domain
0 through 8 and widens the group index only for shift arithmetic.

## Reference receiver cost

`prepareHostEntry` checks the procedure and its callable graph. The receiver now
does that once per immutable entry, then calls `runObserved` with fresh inputs,
fuel, allocation policy and regions for every row. The old and new observers
returned the same complete result for a counterordered 128-row prefix. Complete
process wall times on the same M5 were 10.68 and 10.81 seconds with repeated
preparation, and 0.69 and 0.74 seconds with shared preparation. This measures
test execution, including Lean startup. Native application speed was not timed.

From the repository root, use the pinned Core Lake and prebuilt `vive` and
`nativeC` tools. Each arm takes a fresh output directory beneath the supplied
path. See the [original contract](CONTRACT.md) for the independently retained
inputs and licenses.

```sh
./surface/vive check surface/tests/algorithms/av1-sized-header/source.vive
for arm in core inline shared; do
  python3 surface/tests/algorithms/av1-sized-header/runtime.py "$arm" /tmp/vive-av1-direct --lake "$LAKE"
done
```

## Saved observations

The [Darwin evidence](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/av1-sized-header-darwin-20261113.tar.gz)
keeps the frozen inputs and API expectations, exact Source and observer, original
Core control and license, generated Core and C, native rows, command receipts,
first Source rejection and observer comparison. It was acquired at the input
freeze plus the captured new sources, published at `741a4a892`. An independent
reader decoded the original binary tape and checked each saved native word and
byte after a standard 123-file restore. All 24 libraries from the original and
prepared campaigns were retired after their consumers finished.

```sh
python3 scripts/artifacts.py restore av1-sized-header-darwin --from release
root=.research-cache/evidence/pattern-in-scope/av1-sized-header-darwin-20261113
python3 -O "$root/review_saved.py" "$root"
```

The [registered FFmpeg demuxer follow-up](DEMUXER.md) exercised this parser inside
the original live packet caller over 18 media inputs and 72 I/O histories.
