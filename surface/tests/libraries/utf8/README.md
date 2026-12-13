# Checked UTF-8 validation

The [standard validator](../../../../core/std/utf8.vive) reads a byte
view. It returns the valid prefix length on either exit. On refusal
the error width is zero for an incomplete suffix, 1 for an invalid
lead or first continuation, and 2 or 3 for later continuations.

The [client](source.vive) reports `0, length, 0` for valid input and
`1, prefix, width` for invalid input. A malformed input encoding is
an ordinary result. An invalid subview or an error width outside
0 through 3 refuses before publishing any output.

The [module](modules/client.vive) selects the installed provider.
Call the client with `--core-library` to select a provider explicitly.

<!-- vive:run -->
```sh
./vive run surface/tests/libraries/utf8/modules/client.vive --entry window --inputs hex:ffe282acff 1 4
```

```json
{"status":"ok","result":[0,3,0]}
```

<!-- vive:run -->
```sh
./vive run surface/tests/libraries/utf8/source.vive --core-library std.utf8 --entry validate --inputs '["hex:61c328"]'
```

```json
{"status":"ok","result":[1,1,1]}
```

## Replay the cases

```sh
python3 -m unittest surface.tests.component.test_std_utf8
python3 surface/tests/libraries/utf8/check.py /tmp/vive-utf8
```

The [runner](check.py) reuses the [33 full inputs and six windows](CASES.json).
The Boolean projection uses the same 33 inputs. It records the
source and relocated bundle results from Reference and native C at
`-O0` and `-O3` in a fresh directory. Four [separate controls](controls/CASES.json)
substitute providers to detect a wrong length, reject an invalid
error width and distinguish truncation from a successful empty input.

## Earlier implementation

The [original commands and receipts](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/libraries/utf8/README.md)
refer to the draft interfaces. The remaining sections describe those
earlier runs.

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

The [frozen importing client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/libraries/utf8/modules/client.vive) at5c83348da uses public canonical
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
