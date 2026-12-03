# Core object footprints

Use the [FIFO study](#audio-fifo) to compare the code for separate queue operations. Use the [FIR study](#fir-resampler) to compare one generic callback with six specialized wrappers. Both drivers reconstruct the measured source revisions. Run them from the repository root.

These two studies reissue the actual procedures and compile one ELF object per original export. They report the generated C file, the whole object file, the literal `.text` section and the GNU `size` text/data/bss/total columns. GNU `size` includes read-only sections in its text column. The original generic FIR object, for example, has 6,944 bytes in `.text` and 7,812 in the GNU text column. Final link-time sharing is a separate measurement.

Run on Linux with GNU binutils, Clang 18 or GCC 13 and Lean 4.19.0. The first run builds any missing emitters in an ignored cache. To use an existing compiler and its matching runtime, pass `--core ROLE=/path/to/core`. Use `--issuer historical`, `before` or `after` to select one cohort. Keep the generated units for `size`, `nm`, `objdump` or source comparison with `--artifacts`.

```sh
python3 benchmarks/studies/core/footprints/fifo.py \
  --cc gcc-13 --artifacts /tmp/vive-fifo-objects
python3 benchmarks/studies/core/footprints/fir.py \
  --cc clang-18 --artifacts /tmp/vive-fir-objects
python3 benchmarks/studies/core/footprints/fir.py \
  --issuer historical --cc gcc-13 --artifacts /tmp/vive-fir-gcc
```

## Audio FIFO

The original `d969caad` FIFO has eight exports. The alias repair at `b2d49672` adds the internal transfer export and changes the callback. The integrated identity-map issuer `1352bcf87` produced the original 17 generated-C and whole-object sizes. Each file uses GCC 13.3 with `-std=c11 -O2 -fPIC`. The original table also records byte equality against the owner's experimental copy-map build. Its compiler is a separate historical observation. [Historical FIFO units](history/fifo-units.tsv)

A second cohort replaces the original port's two identity-map calls with a word-and-tail copy. Its local implementation and the initial standard-library implementation at `a2a263a` use the same body, retained in the current word control. The original `bbcd01db95` compiler reproduced all eight C and `.text` sizes. The local and library forms produced eight byte-identical C files and eight byte-identical ELF objects. Each cohort also writes and reads three complete wrapped rings and verifies that an oversized write preserves the backing. [Historical word-control exports](history/port-exports.tsv)

For both FIFO sources, only the write and peek objects changed between the pre- and post-unification compilers. Their `.text` sizes fell from 640 to 470 bytes and from 765 to 528 bytes respectively. The earlier objects import `memcpy`, while the later objects have no undefined symbols. The eight word-library objects stayed byte-identical. The registered and native copy benchmarks measure the execution cost of that change. [Linux object and import results](qualification.json)

## FIR resampler

The generic callback handles width, byte order, interpolation and CPU profile at run time. Six wrappers fix those choices for float32 common, float32 linear or float64 linear and either scalar or detected FMA profile. Each receives the original buffers, lengths and cursor. The study emits the seven separate translation units and compiles them with `-std=gnu11 -O3 -march=native -frounding-math -ffp-contract=off -fno-fast-math`. Twelve finite checks compare the full output and final cursor of each fixed wrapper against its generic counterpart at one and 128 output samples. [Original callback and fixed-wrapper study](../../../../core/bench/ieee/cost/README.md)

On the Xeon, all fourteen original Clang and GCC rows reproduced their GNU text, data, bss and total columns. Under Clang the historical generic object used 7,812 text bytes, while the six separate fixed objects summed to 22,736. The pre- and post-unification compilers both produced 9,854 generic and 18,165 fixed-sum bytes. All seven pre/post object files were byte-identical even though the generated C changed. [Full Linux measurements](measurements-linux.json.gz)

The public `074e509326` checkpoint has the same compiler and runtime files as the original FIR issuer `f48c20ca`. The historical FIFO issuers stage from public checkpoint `80025b367b` with the recorded three-file and ten-file source deltas. A clean GitHub-only source store reconstructed all 205 word-issuer files and all 212 map-issuer files. Fresh Linux builds reproduced the complete C and ELF bytes of all 33 historical units. Both unification controls use their published revisions, `b5df8260c` and `c6014b6e7`. [FIFO issuer source inventory](inputs/issuers.json)
