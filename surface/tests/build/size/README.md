# Opt-in size builds

Use this fixture to measure an executable whose inputs are fixed at build time. For a caller that supplies new inputs on each invocation, use the [shared-library fixture](../library/README.md).

## Build the sum example

From the repository root after [building the developer tools](../../../BUILDING.md), select input 10. The source adds the integers from 0 through 9. Check the result against 45 before comparing file sizes.

```sh
scratch=$(mktemp -d)
./surface/vive build surface/tests/build/size/sum.vive --entry main --opt s \
  --inputs '[10]' --output "$scratch/sum"
"$scratch/sum"
wc -c "$scratch/sum"
python3 -m unittest surface.tests.unit.test_native_build_profiles
```

The [cases](CASES.json) also include the empty sum and a product outside its domain. The [contract](CONTRACT.md) fixes the original comparison of `--opt 0`, `--opt 2` and `--opt s`. The [unit tests](../../unit/test_native_build_profiles.py) cover platform flags and failed builds.

## Linux

The saved GCC 14.2.1 run measured 17,760 bytes at `--opt 2` and 16,616 bytes at `--opt s` for the sum with input 10. The [Linux evidence](EVIDENCE.md) and [original table](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/build/size/README.md#linux) include all three inputs and their outcomes.

## Darwin arm64

At `65f74ddd8`, Apple Clang 21 on M5 Max produced 52,872-byte Mach-O executables at `--opt 2` and 51,368-byte executables at `--opt s` for each input. See the [Darwin receipts](EVIDENCE.md#darwin-arm64) for linked dependencies, results and failure controls.
