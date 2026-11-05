# Surface export footprints

The original nullary outcome change removed four equality tests and nine labels in both lowering modes. The optimized policy code stayed byte-for-byte equal before and after in each mode and compiler. Two independent release comparisons reproduce this result. The first used the `e0a6a02a1` Core issuer with the `e90a99b95` and `f6fff5c41` frontends. The reconciled comparison used its own `493e9bd09` issuer and after frontend, with `e90a99b95` before.

On the original Arch Linux compiler versions, GCC 14.2.1 dated 2024-09-10 produced 71 bytes of ELF `.text` and Clang 18.1.8 produced 56. All 16 extents matched their respective archived records. Ubuntu GCC 13.3 produced 87 bytes on the same checked inputs. [Fresh measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/surface/nullary-original-artifacts.json.gz) · [Original compiler packages](https://archive.archlinux.org/repos/2024/10/01/)

The named-export peer used a separate four-input Defra policy. The `4cbe835bf` frontend reproduced the original array and stream modules in inline and shared mode. The `7bbbf84e` Core issuer reproduced both 7,370-byte composed C units byte-for-byte. Each of the four GCC/Clang products passed 450 original input rows, including 290 refusal sentinels. [Named peer measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/surface/named-peer-artifacts.json.gz)

```sh
./benchmarks/bench study surface-nullary-artifacts --machine-text
./benchmarks/bench study surface-nullary-reconciled-artifacts --machine-text
./benchmarks/bench study surface-named-peer-artifacts --original
```

Use `--gcc` and `--clang` to select installed compiler builds for the nullary studies. Pass `--artifacts DIR` to retain the four emitted Core modules, C units, object files and raw text sections for an edition.
