# Registered MSZH back-pointer instructions

This study counts guest instructions inside FFmpeg 8.1.1's `av_memcpy_backptr` while the registered MSZH decoder reads the original 32-frame AVI. All five programs must reproduce the complete 49,152-byte BGR24 output. The film makes 384 back-pointer calls that copy 48,688 bytes. There are 48 calls at each distance from one through four bytes and 192 at larger distances. The whole-process command clock has its own receiver. [Registered command clock](../mszh/README.md)

## Run

```sh
./benchmarks/bench study ffmpeg-mszh-backptr-instructions -- \
  --cache /tmp/vive-mszh-marks --artifacts /tmp/vive-mszh-traces \
  --out /tmp/vive-mszh.json
```

On Linux the command uses Valgrind Callgrind, Clang, GNU make and Lean 4.19.0. It restores the checked source and original compiler changes from public Git and builds the restricted FFmpeg 8.1.1 SDK. Supply `--ffmpeg-source DIR` or `--ffmpeg-archive FILE` for an offline build, or reuse the same configured build with `--stock-sdk DIR`. A prepared Core checkout can be selected with `--issuer held=CORE`, `loans=CORE`, `before=CORE` or `after=CORE`. The complete five-program command took 2.537 seconds on a prepared Xeon Platinum 8573C.

`--comparison historical` selects stock, the bounded-copy issuer and the loan-aware issuer. `--comparison shipping` selects stock and the frozen b5/c601 pair. `--stage-only` prepares their sources, `--check-only` decodes and grades every selected program, and `--history` reads the three original instruction totals.

The public port at `71cc8e3a` supplies the original checked program, FFmpeg patch, AVI author and reference-pixel producer. The common compiler source plus the two retained changes reconstruct the historical `352b1d65` and `ef2e443e` issuers. All 405 staged Core files per issuer matched their respective original Git trees. Their 7,175- and 7,102-byte C exports matched the archived products byte for byte. The shipping comparison uses the same checked source with the retired storage import removed for c601. The freshly authored AVI and expected frames also matched the original retained files. [Original checked source](https://github.com/vive-code-lang/vive/blob/71cc8e3a046d69aa46287a617b2ef598c33fdf7d/ports/ffmpeg/avutil/backptr/backptr.vive)

## Registered counts

| Program | Original Ir | Source-built Ir |
| --- | ---: | ---: |
| FFmpeg stock | 36,612 | 36,612 |
| Bounded-copy issuer, `352b1d65` | 93,596 | 93,596 |
| Loan-aware issuer, `ef2e443e` | 80,820 | 80,820 |
| Shipping before unification, `b5df8260c` | | 80,820 |
| Shipping after unification, `c6014b6e7` | | 104,800 |

The loan-aware historical issuer saved 12,776 instructions. The shipping post-unification emitter lost a guarded disjoint copy after constant folding. Removing only that guard from the earlier C export reproduced 104,800 instructions. Restoring only the guard to the later export reproduced 80,820. The registered wrapper used 6,144 instructions in all four checked products. The b5 helper used 66,944 instructions and called libc memcpy for another 7,732. The c601 helper used 98,656 instructions and did the copies itself. All four original and crossed shipping programs decoded every pixel correctly. [Core bulk-copy issue](https://github.com/vive-code-lang/vive/issues/87)

The b5 product still took 44,208 more instructions than stock. Five additional controls route one distance class through FFmpeg's original implementation while keeping the checked b5 product for every other call. The complete marked interval took 73,304, 74,708, 73,608 and 74,580 instructions with distances 1, 2, 3 and 4 routed separately. Routing only the 192 longer-distance calls took 64,648. Each control made all 384 calls and matched every output byte. These figures include each control's own dispatch branch. [Original results](original.json) · [Fresh counts and control profiles](qualification.json.gz)

To reproduce the seven controls after preparing the five programs, supply the same stock SDK and frozen Core runtimes.

```sh
python3 benchmarks/studies/ffmpeg/mszh_marks/controls.py \
  --cache /tmp/vive-mszh-marks --stock-sdk /path/to/FFmpeg-8.1.1-build \
  --before-core /path/to/b5df8260c/core --after-core /path/to/c6014b6e7/core \
  --artifacts /tmp/vive-mszh-controls
```
