# Checked UTF-8 validation

Surface calls Core's existing UTF-8 validator through its normal readonly byte
adapter. `validate` returns `Ok(byte_length)` or `Err(prefix_bytes,step)`;
`valid` projects that outcome to Bool. Invalid encoding is an ordinary outcome,
including step0 truncation. Invalid window geometry or malformed provider output
traps and publishes no output. No decoder or Core operation is duplicated.

`prefix_bytes` counts complete scalar encodings before the bad fragment. Step0
means truncation;1 also covers an invalid leading byte or first continuation,
while2/3 identify later continuation failures. Preserve these provider details,
not an invented RFC error taxonomy. Success padding is canonical zero. The API
validates scalar encodings, including NUL/BOM/noncharacters; it does not count
graphemes, normalize text or guarantee assigned characters.

## First standalone gate (#401)

The33 whole-root/six window literals froze at1e1b1e4b9, with source-name correction
and four provider-control expectations atc4f6ca93c. At committed runner04c6e6aec,
the actual gate exits0/reportpasses:103commands all0,144 Reference/288 native
observations. The Boolean projection explicitly reuses33 histories; it adds no
independent decoder cases. Four separate controls pass8 Reference/16 native:
all six intentionally wrong-length outputs differ from the unchanged empty
literal, malformed step4 traps, and ordinary Err0 preserves outcome/Boolfalse.
All28 private libraries retired:435,520 logical/475,136 allocated bytes.

The first Source attempt requires explicit pinned Lake (tool-error3); the next
rejects the private prototype's input name instead of Core's exact src formal.
Only that declaration name changes; expected values remain frozen. Later
0b4978d1b makes the name-mismatch diagnostic actionable without changing admission.
Original attempts and exact tool/source captures remain in `/tmp/vive-utf8-runtime-401`
and `/tmp/vive-utf8-source-{first,second,third}.log`; verified retention is linked below.

```sh
python3 -B surface/tests/libraries/utf8/check.py /tmp/vive-utf8 \
  --lake /absolute/path/to/lake --revision "$(git rev-parse HEAD)"
```

The provider's loaded source closure is compared with456c5f342. Prebuilt compiler
executable build provenance is explicitly unknown; exact executable bytes are
captured separately. This is no fresh/matching-Core-build or native theorem claim.

### Retained standalone receipts

The immutable [private release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
retains `utf8-provider-linux-20261113.tar.gz`: 69 outer files / 5,171,947 bytes
(4,008,167 compressed), SHA256
`efd04e206cced6e9d3b7d0eea924a54d4f6c3bf799083039f062f477f1106f63`.
All 3,389 original source captures remain lossless in one nested archive, with
original relative paths/modes and the original report identity map. Two original
Git source aliases were followed by the capture; their regular captured contents
match the recorded Git targets. This repackaging adds no capture or qualification.

Fresh download, exact outer inventory and nested bytes/modes, original runner Git
sources, isolated catalog restore and optimized saved inspection exit 0. The saved
reader reads archive members and retained Git objects without extracting sources
or executing target tools. Original tool/name failures, frozen cases/controls,
manual API output, full observations and cleanup are retained. Outer exits are
Root-confirmed direct tool receipts, separate from saved command/log outcomes.
[Compact standalone summary](../../../../docs/research/results/utf8-provider-linux.json).

Run from the repository root:

```sh
python3 scripts/artifacts.py restore utf8-provider-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/utf8-provider-linux-20261113/review_saved.py \
  .research-cache/evidence/pattern-in-scope/utf8-provider-linux-20261113
```

The eight provider source files match Git `456c5f342`; prebuilt executable build
provenance remains unknown. Step1 includes invalid leading bytes or the first
continuation, while Step0 truncation remains an ordinary error. These standalone
receipts add no imported-module #402 qualification, Core/native theorem, Unicode
ownership or performance/cost result.

## Ordinary std.utf8 module (#402)

The [frozen importing client](modules/client.vive) at5c83348da uses public canonical
Count/Step/Validation and private provider binding. The actual module lives in
[surface/std](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/utf8.vive). Compilation supplies Core explicitly;
there is no implicit resolver/runtime. Its changed helper-window graph must be
qualified separately with `--modules`. It reuses the original numerical cases
and controls; three Source/API tests pass normal/-O. The module runtime at df5f4c13a exits0:
103 commands,144 Reference/288 native observations from the explicitly reused
cohorts, plus8/16 separate provider controls. All28 private libraries retired:
443,904 logical/483,328 allocated bytes. These receipts remain separate from the
standalone gate at `/tmp/vive-utf8-modules-runtime-402`. The imported gate is now
retained separately: [summary](../../../../docs/research/results/utf8-modules-linux.json)
and [restore inventory](../../../../docs/artifacts/inventories/utf8-modules-linux.json).
All3393 original captures remain lossless in a nested source archive;55 outer
release members download, verify, restore and pass optimized saved inspection
with exit0, without target reruns. The original report retains103 command exits0;
overall0 is prior owner tool history, with no original process sidecar surviving.
Prebuilt tool identities remain run-specific with unknown build provenance.

Existing S-LIBRARY-003/S-MODULE-002 and Core byte/outcome/frame contracts suffice
under D154/C165. Core source/ABI/review lock are unchanged. No Unicode ownership,
performance, binary-size or whole-agent token improvement follows from packaging.
