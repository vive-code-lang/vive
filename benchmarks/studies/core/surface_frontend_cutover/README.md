# Surface frontend cutover

Use this study when changing a frontend, source loader or package driver. Both compilers receive the same source files and export the same C interfaces on one host. The [driver](measure.py) records command latency and package rebuilds during preparation, then checks interfaces and times the compiled functions during comparison. To evaluate a source rewrite with one compiler, see the [production lift](../surface_lift/README.md).

## Choose the path through the compiler

| Program | Path through the compiler | Native oracle |
|---|---|---|
| FFmpeg Paeth predictor | Public standalone Surface check, API and Core lowering | Integer predictor and its tie ordering, including rejected non-octets |
| DefraDB stream action | File-importable Surface module through the Core CLI | All event constructors, both inner-stream states and invalid tags |
| Stdlib byte extent | Framed Surface with a checked Core signature | Unbounded integer product, count/width boundaries and vacant output on refusal |
| Packet consumer | Two logical packages sharing the packet interface, Core byte reader and Surface policy | Borrowed byte range, little-endian fields, short reads, output and private-policy edits |

The imported API workload uses the existing `client1` and `steps` Surface module graph. The package's measured edit flips `value != 0` to `value == 0` in the provider's private policy implementation. The build uses the same cache for the no-op and edited builds. Each cold trial starts in an empty cache. The exported shared library is exercised after both the cold and edited build.

## Prepare and compare

Provide a read-only copy of the baseline fixture tree. From each checkout's root, use `./dev build` to prepare `vive`, `nativeC`, `packageCore`, `declarations` and native Surface CLI (when present). Use separate output directories for each preparation. M5 uses Apple Clang and Linux uses the system Clang.

```sh
before=/path/to/before
after=/path/to/after
work=$(mktemp -d)
study=benchmarks/studies/core/surface_frontend_cutover/measure.py
python3 "$study" prepare --checkout "$before" --fixtures "$before" \
  --revision "$(git -C "$before" rev-parse HEAD)" --output "$work/before"
python3 "$study" prepare --checkout "$after" --fixtures "$before" \
  --revision "$(git -C "$after" rev-parse HEAD)" --output "$work/after"
python3 "$study" compare --before "$work/before" --after "$work/after" --output "$work/paired"
```

Read each arm’s `compile.json` and the paired directory’s `native.json`. For a short functional trial, add `--rounds 1` to each preparation and `--rounds 2 --calls 100` to the comparison. The default schedule collects more samples.

`compile.json` contains the nine randomized fresh-command trials with filesystem caches warm, the object/check counts for each package build and native build clocks. `native.json` records the two preserved revision IDs, public API comparison, per-function oracle samples and paired C execution times. The native timer uses the existing Surface lift driver, alternates timed arm order, reverses shared-library load order for half the trials, and reuses fixed typical and boundary tapes. Every timed call contributes to the verified result witness. All package edits and build products stay under the selected work directory.

## Investigate a change in one clock

Use `compile_pair.py --before BEFORE --after AFTER --fixtures FIXTURES --output DIR` to interleave the complete CLI and cold/no-op/edit package measurements on a busy host. The fixed-seed schedule changes the order of the workloads and the two compiler arms in each trial. A warm-up trial is excluded. Every package trial carries a fresh source directory and cache for each arm.

Use `scaling.py --checkout CHECKOUT --revision REV --output DIR` to grow one module from 8 through 128 procedures or one import graph from 2 through 24 siblings. Its native and historical in-process clocks time a fresh read and check of every source file. The separate command clock includes process startup.

Use `framed.py prepare --compiler CHECKOUT/core/.lake/build/bin/nativeC --revision REV --output DIR` on each compiler revision. Run both from the same source revision containing the authored lifts. For the current checkout, fetch its application sources once with `./benchmarks/bench inputs ffmpeg defradb` before preparing either arm. `framed.py compare --before BEFORE --after AFTER --output DIR` applies the original production input tapes and native caller observers to both results. It compares every machine-text section, records retained argument writes and success/refusal, and executes extra caller timings for any changed machine code. This shares the fixture population, C harness and oracles with the [original Surface lift](../surface_lift/README.md).
