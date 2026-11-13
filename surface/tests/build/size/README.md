# Opt-in size builds

`./surface/vive build FILE --opt s --inputs '[10]' --output PROGRAM` uses `-Os`
and dead stripping. Existing default `2` and explicit `0`/`2` stay unchanged.
Linux adds function/data sections and `--gc-sections`; Darwin selects
`-dead_strip`. Unknown size-build platforms fail before tool execution. Compiler
or linker failure preserves the bytes and permissions of an existing output.

This is the existing scalar, input-specialized **Core observation executable**.
It does not add byte-input hosting or make callable CRC programs CLI-buildable.
Raw Core JSON and the native ABI are unchanged. No LTO, stripping, static linking,
unwind policy, new IR instruction or default optimization change is included.

## Linux

The [frozen cases](CASES.json) and [policy](CONTRACT.md) at `76f8cdea9` precede
implementation. GCC 14.2.1 on Linux produced these complete executable sizes:

| Frozen program/input | `--opt 0` | `--opt 2` | `--opt s` |
| --- | ---: | ---: | ---: |
| Sum 0 through 9 → 45 | 22,112 | 17,760 | 16,616 |
| Empty sum → 0 | 22,112 | 17,760 | 16,616 |
| Domain product trap | 22,112 | 17,760 | 16,616 |

All nine executions preserve their independently specified outcome. Each size
artifact is 1,144 bytes smaller than its `2` control on this toolchain. Files stay
executable; dynamic libc/loader dependencies are recorded separately. These are
input-specialized fixture executables, not full deployment or universal savings.
No throughput or build-time claim follows.

Four mocked boundary tests pass in normal/optimized Python: unchanged old flags,
Linux/Darwin dispatch, unsupported-platform refusal, and atomic failure. All
81 unit tests pass. A separate actual refusing-compiler invocation leaves an
existing target byte-identical and mode `0751`. The Darwin results below were collected separately.
Baseline/candidate Core executable identities match; no new Core build was needed.

[Retained evidence](EVIDENCE.md) preserves the exact reports and producers. All nine
measured executables retired 169,464 logical bytes after consumers; allocated
blocks were not measured. Shared active Core cache remains. The separately
observed declaration-tool rebuild belongs to module tool-history qualification.

The new Core derived-fold source can select arithmetic for size and tables for
speed. These scalar fixtures do not qualify that CRC/table behavior. Retain the
[peer fold study](../../../../benchmarks/results/2026-11-12-derived-folds/README.md)
with its platform, executable-compiler trust boundary and constant-data budget.


## Darwin arm64

Apple Clang 21 built and ran the same nine frozen cases on an M5 Max at
`65f74ddd8`. For each of the three inputs, the complete Mach-O executable was
52,824 bytes at `--opt 0`, 52,872 at `--opt 2`, and 51,368 at `--opt s`.
Size mode saved 1,504 bytes relative to `--opt 2`. The two sum inputs returned
45 and 0, and the product input trapped. All nine executables linked
`libSystem.B.dylib` and had mode `0755`. An actual Clang failure preserved the
previous target's bytes and mode `0751`. [Darwin receipts](EVIDENCE.md#darwin-arm64)
