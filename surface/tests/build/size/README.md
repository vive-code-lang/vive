# Opt-in size builds

Use this fixture to measure an executable whose inputs are fixed at build time. For a caller that supplies new inputs on each invocation, use the [shared-library fixture](../library/README.md).

## Build the sum example

From the repository root after [building the developer tools](../../../BUILDING.md), select input 10. The source adds the integers from 0 through 9. Check the result against 45 before comparing file sizes.

<!-- vive:run -->
```sh
scratch=$(mktemp -d)
./vive build surface/tests/build/size/sum.vive --opt s --inputs 10 \
  --output "$scratch/sum" >/dev/null
"$scratch/sum"
```

```json
{"status":"ok","rows":[{"bank":0,"next":0,"word":45,"receipts":[],"saved":[]}]}
```

Use `wc -c "$scratch/sum"` to measure the emitted file. Repeat with
`--inputs 0` to check the empty sum. For the third [case](CASES.json),
4 × 4 exceeds the result domain of [trap.vive](trap.vive). The original
cases call this a trap. The current executable reports `err` and leaves
the result row vacant.

<!-- vive:run -->
```sh
scratch=$(mktemp -d)
./vive build surface/tests/build/size/trap.vive --opt s --inputs 4 \
  --output "$scratch/product" >/dev/null
"$scratch/product"
```

```json
{"status":"err","rows":[{"bank":0,"next":0,"word":null,"receipts":[],"saved":[]}]}
```

The [contract](CONTRACT.md) fixes the original comparison of `--opt 0`,
`--opt 2` and `--opt s`. Run the [unit tests](../../unit/test_native_build_profiles.py)
to check platform flags and preservation of the previous executable on a failed build.

```sh
python3 -m unittest surface.tests.unit.test_native_build_profiles
```

## Linux

The saved GCC 14.2.1 run measured 17,760 bytes at `--opt 2` and 16,616 bytes at `--opt s` for the sum with input 10. The [Linux evidence](EVIDENCE.md) and [original table](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/build/size/README.md#linux) include all three inputs and their outcomes.

## Darwin arm64

At `65f74ddd8`, Apple Clang 21 on M5 Max produced 52,872-byte Mach-O executables at `--opt 2` and 51,368-byte executables at `--opt s` for each input. See the [Darwin receipts](EVIDENCE.md#darwin-arm64) for linked dependencies, results and failure controls.
