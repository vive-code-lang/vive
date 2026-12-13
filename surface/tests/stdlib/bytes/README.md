# Checked standard byte operations

[std.bytes](../../../../core/std/bytes.vive) fills a checked range and
reverses a mutable view. The [client](client.vive) returns the length
of the selected view. A byte outside 0 through 255 or an invalid
window refuses without changing the buffer.

<!-- vive:run -->
```sh
./vive run surface/tests/stdlib/bytes/client.vive --entry window_reverse --inputs hex:0102030405 1 4
```

```json
{"status":"ok","result":3,"mutableBytes":[[1,4,3,2,5]]}
```

## Replay the cases

```sh
python3 surface/tests/stdlib/bytes/runtime.py /tmp/vive-bytes
```

Choose a fresh output directory. The [runner](runtime.py) checks
[16 frozen cases](CASES.json) and five unaligned windows through the source
and a relocated bundle. Reference reports the resulting bytes. Native C at `-O0`
and `-O3` also checks the surrounding canaries and output slots.
The observations go in `report.json`.

## Earlier implementation

The [original client, commands and receipts](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/bytes/README.md)
used the draft interface. The results below apply to that revision.

The original fill and reverse tests used a local copy of the module
before it declared comparison procedures. That copy needed no provider.

The [contract](CONTRACT.md), [sixteen manual histories](CASES.json) and
[client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/bytes/client.vive) were frozen at `9461883d0` before the library implementation.
They cover empty/singleton/odd/even/duplicate inputs, byte extremes, selected
windows, malformed endpoints and invalid fill values. Both functions return the
selected length. No bytes outside a valid window change; traps publish no result.

The first library smoke exposed a genuine existing linker defect: imported
Source parsed input.len as an imported value. The original exit-1 smoke and a
six-method RED run with three failing positive subcases remain separate. Fix
`3b2ef5546` recognizes only exact local normal incoming Bytes/Words length
members, preserving raw/nominal/unknown/import-value refusals and graph bounds.
Thirty-one focused methods pass normally and with optimized Python. The corrected
smoke emits all eight client products; no manual numerical answer was changed.

The first actual runtime exits 0/report passes: 67 commands, 32 Reference /
64 native observations (both call routes, GCC O0/O3). It captures exact maintained
library bytes, vendors them into a fresh project, and uses normal check/API/body
inspection and eight normal CLI emissions. Every emitted program receives real
Core admission, Reference execution and independently typed C consumers checking
final bytes, canaries and trap sentinels. All sixteen executables are retired:
250,688 logical / 262,144 allocated bytes. No Rust outputs were produced.

The producing base is `3b2ef5546` plus captured uncommitted library/test files,
not a clean-commit run. Original inputs remain unchanged. Library source and all
shared dependencies must count in later source/context/deployment comparisons.
No speed, package-manager, native-refinement or whole-agent token claim follows.
[Retained Linux evidence](EVIDENCE.md) and the independent Darwin relocated-project
guide preserve exact sources, original failures and distinct neighboring modules.



Use an unused output path and stable HEAD/compiler/tools. Core source, ABI,
operations, runtime and reviewed lock are unchanged; this module composes the
existing S-LIBRARY-019/020 and mutable-module contracts.

An independent macOS M5 client moved its complete project to another directory,
then loaded a neighboring project with the same client and public API but a
different implementation of fill. All twelve original API/Core products matched
after the move and after reloading the original in the same process. Only the
neighbor’s fill and window-fill bodies differed. Running the original sixteen
inputs through both Source routes gave 32 Reference and 64 native O0/O3
observations. Two neighboring fill cases gave another 4 and 8 and preserved the
input bytes. A third client without a vendored dependency reported S_IMPORT.
[Darwin receiver, inputs and saved reader](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/std-bytes-darwin-20261113.tar.gz)

## Counted fill

The counted implementation binds the full-word length once and iterates with
an immutable index. It removes the authored mutable counter and its explicit
checked increment. The original sixteen inputs matched the previous function
in both ordinary call modes under Reference and Apple Clang O0/O3. All four
exported APIs matched, and both unchanged reverse entries emitted identical
Core in both modes.

For `fill`, generated Core fell from 1,242 to 1,162 bytes inline and 1,398 to
1,320 bytes shared. Apple Clang O3 produced the same 172-byte arm64 text and
the same relocation to `memset` for each pair. The 384 timed samples in twelve blocks covered eight lengths, 0–65,536 bytes. At 256 bytes all four medians
were 3.41–3.42 ns per fill; at 65,536 they were 491–498 ns. Eight separate
warm compiler rounds measured complete Surface CLI, Core-to-C and Clang
object stages. Old/new inline medians in milliseconds were 163.47/164.92,
23.95/25.30, and 33.96/34.54. These are compiler timings; runtime was measured
separately. [Source, objects' instruction bytes, clocks and saved comparison](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/counted-stdlib-fill-20261113.tar.gz)
