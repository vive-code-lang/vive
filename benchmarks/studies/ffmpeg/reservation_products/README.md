# FFmpeg product studies recovered from workdirs

Each family lives in `<area>/<family>/` and owns its inputs, original observer and qualification. A `study.json` names the arm executables and source roles. Its `driver.py` builds those products and returns the bounded jobs. The shared FFmpeg runner qualifies each job’s complete observable output before collecting alternating or rotating child timings.

The [registered input guide](INPUTS.md) lists the source-build prerequisites, original public media and offline paths for 44 image, video, filter and subtitle families.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py list
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py stage FAMILY --repo . --sources "$SOURCES"
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build FAMILY --sources "$SOURCES" \
    --cache "$CACHE" --archive "$FFMPEG_ARCHIVE" --core "$CORE" --jobs 8
./benchmarks/bench study ffmpeg-port-FAMILY --job JOB --cache "$CACHE" --sources "$SOURCES" \
    --rounds 6 --cpu 4 --artifacts "$OUT"
```

### Source and product directories

Run the commands from a Git checkout of the suite. The runner records that checkout's revision. Staging writes under `$SOURCES/reservation-products`. Individual port sources go in `FAMILY/ROLE`, shared port sources in `shared/NAME` and compiler sources in `issuers/NAME`. Building writes the executables under `$CACHE/historical/reservation-products/FAMILY`, at the relative paths listed in the family's `study.json`.

Use the same `--cache` and `--sources` paths when building and running. The runner defaults to `.research-cache/ffmpeg` in the parent of the common Git directory, so linked worktrees share a cache. Its default source directory is `$CACHE/historical/sources`. When a registered video, AVFilter or FFplay builder finds a skipped member patch, it preserves the old files and writes the repaired actor under `source-reissues/registered` beside them. The normal run finds that actor. Use `--arm NAME=/absolute/path` for an explicitly supplied executable and `--artifacts DIRECTORY` to retain the observations.

A source role specifies a public Git `base`, the original `revision`, the required `files`, and an optional relative Git `patch`. A role may also supply a retained `directory` with the original project sources and notices when the original commit is unavailable in a public checkout. Keep each source revision and any recovered or substituted inputs explicit. Store source snapshots under `SOURCES/reservation-products/FAMILY/ROLE`. Build products under `CACHE/historical/reservation-products/FAMILY/`. The common stager preserves the repository and FFmpeg license notices. Source roles and shared issuer records can specify an ordered `patches` list to reuse an earlier source change. The stager applies each listed patch inside the same temporary checkout before installing the result.

```json
{
  "id": "example",
  "title": "Registered example decoder",
  "scope": "Decode the complete fixture and compare all output samples before timing.",
  "arms": {"stock": "stock/ffmpeg", "checked": "vive/ffmpeg"},
  "inputs": {"clip": "fixtures/clip.bin"},
  "sources": {
    "provider": {
      "base": "PUBLIC_GIT_REVISION",
      "revision": "ORIGINAL_GIT_REVISION",
      "files": ["ports/ffmpeg/example/build.py", "ports/ffmpeg/example/decode.vive"],
      "patch": "sources/provider.patch"
    }
  }
}
```

Implement `jobs(study, products, work) -> list[model.Job]`. Use `study.exe(products, arm)` for an executable, `study.input(products, name)` for a retained fixture or `--input` override, and `study.source(products.sources, role)` for a staged tree. A job records the original unit and count. Use its `qualification` command when the original timed command discards its output. An `inner_timer` can record a resident operation separately from total process time. A build driver implements `build(study, args)` and receives `args.archive`, `core`, `native_c`, `cc`, `jobs`, `arm`, `tools` and `inputs`. Named SDK or compiler overrides use `--tool NAME=PATH`.

Register the historical source, observed metrics, evidence and relevant native cases in a coverage row with ID `ffmpeg-port-FAMILY`. Its bounded replay runs `python3 benchmarks/studies/ffmpeg/run.py port-FAMILY`. Distinguish a source-backed representative from an exact archived product, and record a target or proposed control separately from measured observations.

A family can set `default_jobs` to its fast selection. Repeat `--job` to run any other registered shape. For commands whose input is a pipe, set `Job.stdin_files` to the input path for each arm. The runner reads the input once before qualification, writes it to a real pipe, and collects the direct child’s wall time, CPU and peak RSS.

The R48 compiler is shared across the reservations that used it. Declare a source role as `"issuer": {"issuer": "ff407853"}` and set `"compiler": "issuer"` to build its exact `nativeC` and runtime on the first preparation. The source cache stores one copy under `reservation-products/issuers/ff407853`. Install Lean 4.19.0 or pass `--tool lake=/path/to/lake`. The `--core` and `--native-c` flags select an already built issuer.

Run the default jobs with `./benchmarks/bench study ffmpeg-port-bmp`. Add `-- --all-jobs` to run every bounded media and transport selection, or repeat `--job NAME` to measure a subset. `--artifacts DIR` retains the observed output and per-arm clocks.
