# Replay the archived FFmpeg product studies

The family guides below record experiments from the historical benchmark suite. To follow their `./benchmarks/bench study ffmpeg-port-…` recipes, run them from the root of a checkout at `ffe98f2425b0adddb0297842b127ad5673c5f71c`, which contains the original launcher and its selector catalog. [Frozen collection and recipes](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/studies/ffmpeg/reservation_products/README.md) · [Original launcher](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/bench) · [Example BMP selector](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/coverage/ffmpeg-bmp-aura2.json)

For current performance work, start with `./benchmarks/bench study --area ffmpeg` and the [maintained FFmpeg study guide](../README.md). To replay an archived family from the current checkout, use the direct driver below. Treat measurements from a new build as a separate run with its own inputs, compiler, host and products.

## Replay a product family from this checkout

Each family lives in `<area>/<family>/` and owns its inputs, original observer and qualification. A `study.json` names the arm executables and source roles. Its `driver.py` builds those products and returns the bounded jobs. The shared FFmpeg runner qualifies each job’s complete observable output before collecting alternating or rotating child timings.

From the repository root, list the families and choose a `FAMILY` and `JOB` from its guide. Set `SOURCES` and `CACHE` to scratch directories, `OUT` to a new output directory, `FFMPEG_ARCHIVE` to the pinned source archive, and `CORE` to the matching built compiler directory. The family guide specifies any extra build inputs. [Source prerequisites and media](INPUTS.md)

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py list
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py stage FAMILY --repo . --sources "$SOURCES"
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build FAMILY --sources "$SOURCES" \
    --cache "$CACHE" --archive "$FFMPEG_ARCHIVE" --core "$CORE" --jobs 8
python3 benchmarks/studies/ffmpeg/run.py port-FAMILY --job JOB --cache "$CACHE" --sources "$SOURCES" \
    --rounds 6 --artifacts "$OUT"
```

The direct driver writes `$OUT/report.json` with the commands, output sizes and per-arm samples. For example, run `python3 benchmarks/studies/ffmpeg/run.py port-bmp` to time the default BMP jobs with products in the default cache. Pass `--cache DIR` for another location. Add `--all-jobs` for all registered shapes or repeat `--job NAME` for a subset. [Product driver](../run.py) · [Family lookup](__init__.py)

### Source and product directories

Run the commands from a Git checkout of the suite. The runner records that checkout's revision. Staging writes under `$SOURCES/reservation-products`. Individual port sources go in `FAMILY/ROLE`, shared port sources in `shared/NAME` and compiler sources in `issuers/NAME`. Building writes the executables under `$CACHE/historical/reservation-products/FAMILY`, at the relative paths listed in the family's `study.json`.

Use the same `--cache` and `--sources` paths when building and running. The runner defaults to `.research-cache/ffmpeg` in the parent of the common Git directory, so linked worktrees share a cache. Its default source directory is `$CACHE/historical/sources`. When a registered video, AVFilter or FFplay builder finds a skipped member patch, it preserves the old files and writes the repaired actor under `source-reissues/registered` beside them. The normal run finds that actor. Use `--arm NAME=/absolute/path` for an explicitly supplied executable and `--artifacts DIRECTORY` to retain the observations.

A source role specifies a public Git `base`, the original `revision`, the required `files`, and an optional relative Git `patch`. A role may also supply a retained `directory` with the original project sources and notices when the original commit is unavailable in a public checkout. The common stager preserves the repository and FFmpeg license notices. Source roles and shared issuer records can specify an ordered `patches` list to reuse an earlier source change. The stager applies each listed patch inside the same temporary checkout before installing the result.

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

The family driver defines `jobs(study, products, work) -> list[model.Job]`. It gets the executable from `study.exe(products, arm)`, the fixture or `--input` override from `study.input(products, name)`, and the staged tree from `study.source(products.sources, role)`. A job records the original unit and count. A separate `qualification` command checks the output when the timed command discards it. An `inner_timer` can record a resident operation separately from total process time. A build driver implements `build(study, args)` and receives `args.archive`, `core`, `native_c`, `cc`, `jobs`, `arm`, `tools` and `inputs`. Named SDK or compiler overrides use `--tool NAME=PATH`.

A historical coverage row named `ffmpeg-port-FAMILY` records the source, measured quantities, evidence and related native cases. Use `./benchmarks/bench coverage ffmpeg-port-FAMILY --details` to find the record in this checkout.

The `default_jobs` field selects the fast jobs. For commands that read from a pipe, `Job.stdin_files` names the input path for each arm. The runner reads the input once before qualification, writes it to a real pipe, and collects the direct child’s wall time, CPU and peak RSS.

The R48 compiler is shared across the reservations that used it. A manifest with `"issuer": {"issuer": "ff407853"}` and `"compiler": "issuer"` builds that revision’s `nativeC` and runtime on first preparation. The source cache stores one copy under `reservation-products/issuers/ff407853`. Install Lean 4.19.0 or pass `--tool lake=/path/to/lake`. The `--core` and `--native-c` flags select an already built issuer.
