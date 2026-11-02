# Registered AVBufferPool callback counts

Run the original threaded API client and 19-frame video command through standalone and combined FFmpeg 8.1.1 AVBufferPool registrations. The combined registration also installs the checked ordinary AVBuffer provider. The Linux linker wraps 33 checked crossings and native pool operations. For each symbol the observer records calls, successes, successful nonzero returned values, and successful values equal to one.

```sh
./benchmarks/bench study avutil-pool-callbacks
./benchmarks/bench study avutil-pool-callbacks --full
./benchmarks/bench study avutil-pool-callbacks --full --compiler before
./benchmarks/bench study avutil-pool-callbacks --full --compiler after
./benchmarks/bench study avutil-pool-callbacks --history
```

The ordinary command observes 132 symbol rows and 528 counters. The full command runs six original clients through each registration. The 19- and 769-frame gray films pass through split, hflip and vstack. The 8,191- and 1,048,583-sample audio films pass through the original 97-sample block, reverse and 61-sample block filters. The API client exercises allocation refusal, owner release, cache order and four concurrent holders. The frame client checks three-plane video, one-plane audio, ten-plane audio and a refused plane allocation. Each process must reproduce the full output and thirteen ownership balances. The archived route also recounts the five separate stage, command and compiler timing tables.

The source builder reconstructs the nine original pool and buffer inputs from the published AVUtil benchmark subjects and a scoped historical patch. Public revision `3ec18d8b5` supplies their three imported standard-library files. The checked exports use the original `75e05043a` issuer. The two C clients come from `84cc41f3db`, along with the original media generators, linker interposition and ownership equations. The cold public source stage reproduced all 12 port/library files, 145 historical issuer inputs and both original C clients byte for byte. The observer builds the original stock FFmpeg configuration. The product cache retains the wrapped FFmpeg commands, native API and frame clients, and 17 generated C units per compiler. Pass `--repo`, `--source`, `--native-c` or `--stock-build` to supply a prepared source or product. Use a separate `--cache` to compare another stock configuration. The `--stage-only` historical command restores the checked sources and issuer without compiling the SDK.

The normal receiver chooses one allowed CPU, or the CPU selected by `--cpu`. On a Xeon Platinum 8573C, all three prepared ordinary commands matched the original 528 counters in 0.202–0.204 s. Twelve complete one-CPU executions matched all 1,584 original values per run, including two each under the frozen before and after compilers. Nine four-CPU controls observed 92 scalar coordinates whose value changed across the cohort. The changes came from media jobs allocating a fresh pool entry or reusing a cached entry. Every full output and all ownership balances passed in both configurations. Run `--full --inherit-affinity` to observe the permitted CPU set. The 24 qualified commands collected 8,712 symbol rows, 34,848 scalar counters and 3,432 ownership balances from 264 real children. [Source and qualification](qualification.json) · [Complete fresh observations](source-built.json.gz) · [Original 396 rows](../evidence/buffer_pool/resource-counts.tsv.gz)

The retained FFmpeg-derived source keeps its LGPL notices. [FFmpeg license](../../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1)
