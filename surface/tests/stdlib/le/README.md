# Little-endian integer fields

[std.le](../../../../core/std/le.vive) shares its `Width` and
`WriteError` with [std.be](../be/README.md). The
[client](client.vive) and [observer](../wire.vive) retain the two
scalar outputs of the frozen cases. An invalid width or subview
refuses. A short view reports `1, 0` before checking whether the
value fits. Overflow reports `1, 1`. Both leave the bytes unchanged.

<!-- vive:run -->
```sh
./vive run surface/tests/stdlib/le/client.vive --entry window_write --inputs hex:ffffffff 1 4 2 4660
```

```json
{"status":"ok","result":[0,2],"mutableBytes":[[255,52,18,255]]}
```

## Replay the cases

```sh
python3 surface/tests/stdlib/le/check.py /tmp/vive-le
```

The [runner](check.py) expands the [ten wire values and fifteen
boundaries](CASES.json) into 55 cases. It checks the source and a
relocated bundle in Reference and native C at `-O0` and `-O3`.
Choose a fresh output directory. The observations go in `report.json`.

## Earlier implementation

The [original client, commands and receipts](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/le/README.md)
used the draft interface. The results below apply to that revision.

The [contract and literal answers](CONTRACT.md) were frozen at `c4278b522` before
the module implementation. Ten literal wire/value pairs expand into forty
success/short histories; fifteen boundaries cover high words, all-zero fields,
fit failure, invalid widths, windows and explicit big-endian comparison. The
three-module client uses std.le and std.be through ordinary Source resolution.

The first actual run exits 0/report passes: **55 histories, 110 Reference /
220 native** observations across both normal call modes and GCC O0/O3, with
61 successful captured commands. Reference observations retain exact outputs and
final bytes. The existing byte-tape native observer checks output sentinels,
full backing bytes and surrounding canaries; it reports failures rather than
saving separate per-call success transcripts. This is a reused observer, not a
new native theorem. Producing base `c4278b522` plus captured module/producer files
and prebuilt Core identities is not a clean-commit or fresh-Core qualification.

All twenty owned shared libraries were retired after the producer exited:
298,624 logical / 327,680 allocated bytes. No Rust output was produced.
The immutable [evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
retains `stdlib-little-endian-linux-20261113.tar.gz`: 104 files / 918,068 bytes
(183,483 compressed), SHA256
`d11cd7e1923f63fd19aa29b7fb837b71881aaa7a22e70573df91a6a9ada421f6`.
All 56 captured inputs match implementation `ecc30be66`; frozen inputs remain
exact. The packet includes original stdout/stderr/exit, complete Reference
outputs, native observer/module/producer snapshots, Core tool digests and cleanup.
Fresh download, exact member bytes/modes/digests, catalog restore and optimized
saved inspection exit 0. The saved reader executes no target; separate per-call
native success records were not captured.
[Compact retention summary](../../../../docs/research/results/stdlib-little-endian-linux.json).

```sh
python3 scripts/artifacts.py restore stdlib-little-endian-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/stdlib-little-endian-linux-20261113/review_saved.py \
  .research-cache/evidence/pattern-in-scope/stdlib-little-endian-linux-20261113
```

