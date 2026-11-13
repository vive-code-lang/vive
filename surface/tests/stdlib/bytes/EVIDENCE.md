# Retained Linux std.bytes evidence

The immutable [private release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
contains `stdlib-bytes-linux-20261113.tar.gz`: 159 files, 940,599 uncompressed
bytes and 189,344 compressed bytes. SHA256:
`28d25904f5a7c80657d52a5b024e3b957d5364b60a0158727b9be4faf92feb6e`.

```sh
python3 scripts/artifacts.py restore stdlib-bytes-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/stdlib-bytes-linux-20261113/review_saved.py \
  .research-cache/evidence/pattern-in-scope/stdlib-bytes-linux-20261113
```

Upload, fresh download, exact archive/member bytes/modes/digests, standard
catalog restore and optimized saved inspection exit 0. The small reader checks
all expected records, actual command exits, source/dependency identities,
previous failures and retired outputs. It invokes no target. No extra target
run, corruption campaign or benchmark was added.

The [contract](CONTRACT.md), [sixteen manual histories](CASES.json) and
[client](client.vive) remain byte-identical to `9461883d0`. The maintained
`surface/std/bytes.vive`, receiver and Reference observer match published
implementation `26abcea98`. Full compiler captures match narrow linker fix
`3b2ef5546`. Producing provenance is `3b2ef5546` plus captured std/receiver files,
not a clean-commit qualification. All 54 input identities and prebuilt tool
identities are retained, along with the exact ordinary two-module vendor tree.
All three initial/corrected/runtime std copies match maintained source.

The first Source smoke exits 1: module linking misclassified builtin view `.len`
as an unsupported imported member. The six-method RED test run exits 1 with
three positive-subcase errors. Those original receipts and the regression
source remain retained. The narrow linker correction preserves Source and
numerical answers. Corrected smoke produces eight products; 31 focused methods
pass normally and under optimized Python. Spec write/check logs and their actual
exit-0 sidecars are included.

The first actual runtime exits 0 with 67 successful commands, 32 Reference /
64 native observations and eight normal CLI emissions. These repeat the same
sixteen manual histories across inline/shared and GCC O0/O3. Fill and reverse
compose through ordinary two-module whole-root/window clients. Every product
receives real Core admission, Reference execution and independent typed C
consumption. Full returned values, final bytes, canaries and unpublished trap
outputs match frozen expectations. All eight smoke products match actual CLI
products byte for byte; normal and emitted API products agree.

This is explicit vendoring at the existing entry-rooted import boundary. It adds
no global module search, installation authority, provider, syntax or Core ABI.
Generated C, GCC and OS adapters keep their trust boundaries. General stdlib,
mutable traversal, native refinement, performance/application parity and the
minimum whole-agent 2x gate remain outside this finite evidence.

All sixteen owned executables were retired: 250,688 logical / 262,144 allocated
bytes. No Rust output was created; shared active Core Lean tools/cache remain.
No executable, build cache or private configuration is archived, and no Core
rebuild or reviewed-lock refresh was required.
[Compact Linux summary](results/linux-summary.json).
