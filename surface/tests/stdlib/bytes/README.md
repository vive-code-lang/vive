# Checked standard byte operations

[std.bytes](../../../std/README.md) supplies ordinary Source fill/reverse
operations through the existing edit-Bytes/helper/window rules. It needs no
provider, compiler intrinsic or implicit runtime. The module remains an explicit
vendored dependency within the entry directory's existing two-module profile.

The [contract](CONTRACT.md), [sixteen manual histories](CASES.json) and
[client](client.vive) were frozen at `9461883d0` before the library implementation.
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

```sh
python3 surface/tests/stdlib/bytes/runtime.py /tmp/vive-stdlib-bytes \
  --head "$(git rev-parse HEAD)"
```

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
