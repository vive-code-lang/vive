# Little-endian fields, ordinary Vive

`std.le` reads and writes leading fields of one through eight bytes. Its public
Width, Word and Error domains remain distinct from std.be; callers convert
explicitly when combining the modules. Pass a checked half-open window for an
offset field. Short input/output is Err(0), a nonfitting value is Err(1), and
short takes precedence. Both ordinary refusals leave the destination unchanged.
Invalid widths or windows trap without publishing a result.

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

```sh
python3 surface/tests/stdlib/le/check.py /tmp/vive-stdlib-le \
  --lake /path/to/lake --cc gcc
```

Use an unused output directory. The producer retains its generated products;
retire native outputs after its process and downstream consumers finish.

Both paired specifications were reviewed: these are ordinary library contracts
under existing S-NUMERIC, S-ITER and S-MODULE-010 rules. No grammar, capability,
Core operation, ABI, compatibility manifest or source-review lock changes.
Application consumers, performance/size and whole-agent token gates stay separate.
