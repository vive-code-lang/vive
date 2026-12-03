# Declaration snapshot and source queries

`python3 benchmarks/studies/surface/declarations_snapshot.py` runs from the repository root and compares six clients against each of the original cursor and file cleanup-policy providers. Install the pinned Lean 4.19.0 toolchain and make the two public source revisions available in Git. The first call builds the parent and candidate declaration executables in the benchmark cache. Use `--prepare-only` to build them separately.

For the original balanced schedule, run `python3 benchmarks/studies/surface/declarations_snapshot.py --blocks 12 --output report.json`. Each observation starts a new process on a warm filesystem. The first six rounds rotate the six clients forward, and the last six rotate them in reverse. The timer covers the spawn, complete output capture and wait. The original Surface observer obtains peak RSS from `wait4` for that child. The report also saves one complete stdout per operation and verifies that the snapshot contains the ordinary public interface and the exact loaded file bytes. The report expresses RSS in bytes.

The two ordinary queries compare the parent and candidate Core tools. The other four clients compare Surface's `lean --run` snapshot and source adapters with Core's compiled `declarations --snapshot` and `--sources`. Each pair must return the same complete JSON bytes for its fixture. Snapshot queries check the linked provider and return its interface and original sources. Source-only queries read the source closure. The elapsed times include Lean startup for the interpreted clients.

The historical candidate was 08fdd9a27 and its parent was 7470562f3. The later API release at 87ada7028 and the provider-bound edit benchmark measure separate parts of this workflow. The original 144 process observations and the source-built replay are recorded in the study evidence.

The Linux runs use the pinned Lean toolchain. On macOS 26, link the declaration executable with Apple Clang using `LEAN_CC=/usr/bin/clang` and `MACOSX_DEPLOYMENT_TARGET=26.0`. Include the pinned Lean distribution’s `lib/lean` and `lib` in `LIBRARY_PATH`.

## Measured queries

The original run and the recorded source-built replay each contain 144 observations. Entries below are median process milliseconds.

| Query, first client → second client | Original cursor | Fresh cursor | Original file policy | Fresh file policy |
| --- | ---: | ---: | ---: | ---: |
| Public, parent → candidate | 5.71 → 5.68 | 4.54 → 4.39 | 5.82 → 6.05 | 4.55 → 4.63 |
| Snapshot, Surface adapter → compiled CLI | 257.59 → 5.67 | 224.25 → 5.01 | 266.57 → 6.22 | 214.25 → 4.91 |
| Sources, Surface adapter → compiled CLI | 230.69 → 5.31 | 195.12 → 4.24 | 231.58 → 5.23 | 184.80 → 4.19 |

On the fresh Xeon Platinum 8573C run, the historical Python `wait4` observer reported 418–450 MiB peak RSS for the interpreted clients and 18 MiB for the compiled clients. Both Core modes and both Surface adapters returned the exact public interface or loaded file bytes requested.

The original Linux executable grew from 30,338,424 to 30,373,792 bytes. The fresh source build grew from 30,603,472 to 30,637,512 bytes. The original ELF files were unavailable for a byte-level comparison. [Individual observations and source qualification](qualification.json.gz)

## Resident memory control

Run `python3 benchmarks/studies/surface/declarations_snapshot.py --rss-control --output rss.json` to repeat every query from a small native launcher after the timed samples. The control checks the complete output bytes again. It also runs an empty child and two compiled cursor queries while Python holds 0, 32 and 64 MiB of additional resident memory. The native launcher uses the same `posix_spawnp` and `wait4` calls.

On Xeon, the unchanged cursor query's Python-launched peak rose from 18.00 to 49.50 and 82.13 MiB. The native-launched peaks were 14.25, 14.25 and 15.00 MiB. An empty native-launched child reported 0.75 MiB. Across the original twelve clients, the independent native observations were 13.50–15.00 MiB for the compiled programs and 418.46–449.57 MiB for the interpreted programs. This control identifies the launcher contribution to small Linux process RSS measurements. [All native peaks and held-memory trials](rss-control.json.gz)

On M5 Max, an installed Core declaration reader returned the complete interface, snapshot and source bytes for both fixtures. Holding the same 0, 32 and 64 MiB in Python left the compiled cursor query at 11.28 MiB and the compiled snapshot at 11.36–11.38 MiB. These six compiled-mode observations qualify the Darwin memory control separately from the original Linux compiler cohort. [Darwin control](rss-darwin.json.gz)
