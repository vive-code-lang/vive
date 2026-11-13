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
298,624 logical / 327,680 allocated bytes. No Rust output was produced. Raw
capture and cleanup receipt: `/tmp/vive-stdlib-le-393-1113`, plus sibling
stdout/stderr/exit; immutable release retention is pending.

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
