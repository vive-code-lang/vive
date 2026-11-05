# Conversion guard qualification

The candidate removes only a redundant **conversion** guard after its operand
has been fully evaluated. If the operand's declared numeric domain is `[a,b]`
and the target is `[c,d]`, containment `c <= a` and `b <= d` implies the target
check succeeds for every already-valid operand. The conversion still snapshots
the value and preserves source evaluation order. Nominal types remain distinct.

This is conditional on the existing emitter invariant: a successful numeric
expression satisfies its declared domain. Entry checks, Core provider result
checks, every arithmetic intermediate and narrowing conversions must establish
that invariant before their value is used. A declaration about a raw provider
word is not proof that the returned word is valid. The optimization does not
cache facts about mutable locals, infer bounds from branch predicates, or widen
an intermediate expression to match its eventual result type.

`cases.json` froze 29 literal observations at `e1bb6ae1`, before the change.
The public receiver exercises both call strategies through Core admission,
Reference, native O0/O2 and fatal ASan/UBSan, including untouched output sentinels
on traps. The mandatory companion runs are the unchanged normal failure-scope
matrices, covering actual provider successes/refusals, malformed outputs,
consumed owners and modeled-trap finalization. None is a proof of general native
correctness or asynchronous resource completion.

```sh
.venv/bin/python surface/tests/conversions/check.py \
  --artifacts /tmp/vive-conversions --core-tools-built-from HEAD
```

Build `vive` and `nativeC` from the same Core source first. Reports retain actual
command outcomes and emitted/native sizes. Per-command elapsed time includes
startup and is an observation, not a controlled speed benchmark. Instrumented
fixture executables do not measure complete application deployment size.

## Recorded scalar result

The unoptimized-guard source at `29b461a9` and containment source at `11389f23`
each pass 58 Reference and 174 native observations. The retained [before](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/conversion-guards/before.json)
and [after](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/conversion-guards/after.json) records
cover nine functions through each of the two emitters:

| Sum across 18 exports | Before | After |
| --- | ---: | ---: |
| Emitted Core bytes | 8,616 | 8,254 |
| Generated C bytes | 17,956 | 17,114 |
| O0 fixture `.text` bytes | 16,106 | 15,658 |
| O2 fixture `.text` bytes | 6,520 | 6,520 |

Core output falls 4.2% and C output 4.7%. O2 native text and the ordinary O0/O2
ELF file lengths do not improve. These sums compare the same independent exports;
they are not the size of one linked program. Sanitizer instrumentation/debug
metadata is not a product footprint. No compile-time or runtime-speed improvement
is established by the per-command elapsed times.

Both unchanged resource matrices also pass at `11389f23`: 945 native/315
Reference observations for the original forms and 651/217 for the neighbors.
The [resource receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/conversion-guards/resources.json)
and [neighbor receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/conversion-guards/neighbors.json)
retain malformed provider values, error precedence and actual cleanup events.
For the inline/shared main resource clients, generated C shrinks by 168 bytes
per entry. O2 text remains 4,553 bytes for replace and 4,569 for keep, still
160 bytes above their corresponding manual controls. The pilot does not close
that difference or establish a full deployment win.
