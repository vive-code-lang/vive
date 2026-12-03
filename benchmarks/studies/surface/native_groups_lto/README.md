# Full LTO on Surface native export groups

The [November 15 campaigns](../../../results/2026-11-15-surface-native-groups-lto/README.md) measured full link-time optimization (LTO) on `surface/vive build-lib --entries` at compiler revision `57bc34d35`. To recompute the paired medians, [restore the two saved runs and use the report reader](../../../results/2026-11-15-surface-native-groups-lto/README.md#raw-evidence).

The study asks whether full LTO would help users of the published libraries. A C application includes the published umbrella header and loads the published shared library. The stock and LTO arms use the same generated C, APIs, headers, client executable and input bytes. The treatment adds `-flto` to the native compiler’s normal invocation. It needs GCC or Clang with a working full-LTO linker plugin.

## Run on Linux

For fresh timings, use this checkout’s driver and supply a separate checkout containing the [measured compiler and source at `57bc34d35`](https://github.com/vive-code-lang/vive/tree/57bc34d35fbb80b4a9d0612cd8c7d2a6d8af0f96/surface). Build `vive`, `declarations` and `nativeC` there with its pinned Lean 4.19.0. The search input at that revision is a standalone Surface module. At `6110b25923` it requires a checked provider, so the original search command stops with `S_LIBRARY`. In a smoke run on Xeon Platinum 8573C, Clang 18 completed both media cases before that refusal. GCC 13 stopped at the media `-Os` comparison because the linked consumers had different ELF string tables.

On a quiet little-endian x86-64 host, run the recorded comparison from the root of the checkout containing this driver. Set `root` to the absolute path of the built `57bc34d35` checkout. The example compares GCC 13 and Clang 18, each with its full-LTO linker plugin.

```sh
root=/path/to/vive-at-57bc34d35
cpu=$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')
cd benchmarks/studies/surface/native_groups_lto
python3 run.py /tmp/native-group-a --root "$root" --cpu "$cpu" --cc gcc-13 --cc clang-18 --seed 4071115
python3 run.py /tmp/native-group-b --root "$root" --cpu "$cpu" --cc gcc-13 --cc clang-18 --seed 4071116
```

Each run writes its exact host/toolchain conditions, generated units, complete bundles, actual consumers, ELF inspection and every paired timing to the output directory. Arm order alternates across blocks, then shuffles with the specified seed. The full campaign uses nine fresh build pairs and 21 process pairs per workload, compiler and optimization level. To smoke-test the entire flow, pass `--build-blocks 1 --blocks 1 --block-seconds .001`. Single pairs verify execution only.

## What the clients exercise

- The media client scans the original three-packet FFmpeg R210-source IVF fixture and a generated 4,096-packet stream from each of two exported AV1 entries. One entry receives a pointer to the remaining frame. The other receives the full backing buffer and a frame window. Both traverse from one OBU header to the next using the returned span. The held-out stream varies header extension, splits sizes across one to three bytes and crosses the 127/128-byte boundary. A separate reader determines the expected span, payload and kind for every OBU. The Source is LGPL-2.1-or-later. The caller checks nominal errors, trapping windows and unchanged backing memory.
- The ordered-search client issues 4,096 equal-range queries over a 1,024-word posting index, then repeats on a 16,384-word index. It calls the public `bounds`, `lower` and `upper` functions on each view. The test includes duplicate runs, absent keys, extreme keys and full, interior and empty views. Python’s standard-library bisection determines the expected endpoints and result tags. Both clients verify elapsed-work observations outside the clock.
- An earlier selection grouped the storage-key writer’s `width`, `write` and `window`. Group publication refused the mutable owner input with `S_EXPORT_GROUP` before native compilation. The ordered-search workload was selected separately before measuring it. The writer has no LTO timing. The selection and frozen workload definitions are in the run’s retained evidence.

## Reading the clocks and bytes

`publish` includes the Source/Core tools, native compile/link and real package publication. The low-overhead compiler wrapper writes the same phase receipt in both arms. Generated units are captured in a separate untimed build. `compile_link` surrounds the native compiler subprocess alone. The consuming app is built once per arm at O2, and both binary files must be byte-identical.

`startup` surrounds creation, dynamic loading, immediate return from `main` and process exit with warmed files. `first_work` times one complete input after the fresh process has opened and read it. It includes first calls into the DSO. `steady_work` times repeated scans of the same input. Both arms use the same number of rounds, calibrated outside the timed blocks. The consumer checks all result digests and verifies the input and guard bytes stayed intact. These are per-call measurements of the specified clients. The original three-frame first-work result includes only seven calls.

`products.json` lists every SDK file, the executable, any added application notice, input data and all host-resolved ELF dependencies. Its installed-closure total charges the executable, SDK, notices, dynamic loader and libc once each. Input bytes are separate. The machine already supplies the platform ELF files. Headers, APIs, manifest and notices count toward SDK distribution even though the loader does not map them. The raw ELF reports retain defined and undefined symbols, symbol versions, dependencies, sections, relocations and runpaths. This study does not redistribute the host root filesystem.

Each paired ratio is LTO time divided by stock time. The interval is the benchmark suite’s conservative 95% sign-test interval on the paired ratios. See [the original GCC probe](../../../../docs/research/cross-root-native-sharing.md) for the earlier size-only UTF-8 and scalar groups.

Read a saved Linux run from this study directory on any host with Python. This command recomputes the medians and intervals from the paired observations and prints tab-separated values.

```sh
python3 report.py /tmp/native-group-a /tmp/native-group-b > native-group-timings.tsv
```

The [provider export follow-up](../../../results/2026-11-15-surface-provider-export/README.md) compares actual checked worker identities and compiler time across the UTF-8 provider, ordered-search and AV1 groups.
