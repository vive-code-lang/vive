# FFmpeg acceptance tests

Run FFmpeg's upstream FATE recipes and references against the stock and
Surface-backed builds from [media_build.py](../media_build.py). Use the same
profile on both sides. The restricted configuration exercises the enabled
providers. The default built-in software configuration has a larger catalog.
The build report records which native objects call a checked Surface export.

```sh
mkdir -p /tmp/vive-ffmpeg/samples
rsync -rltLW rsync://fate-suite.ffmpeg.org/fate-suite/ /tmp/vive-ffmpeg/samples/
python3 ports/ffmpeg/upstream/fate/run.py \
  --stock /tmp/vive-ffmpeg/builtin/stock --vive /tmp/vive-ffmpeg/builtin/vive \
  --samples /tmp/vive-ffmpeg/samples --out /tmp/vive-ffmpeg/builtin-fate -j16
```

Omit `--samples` to run the self-contained tests. Use `--suite external`
to run only the additional sample-dependent targets, `--suite hardware` to
run upstream's separately scheduled hardware tests, or repeat
`--target fate-NAME` to reproduce individual cases. Either build can run
alone. A single paired run gives both binaries the same sample directory.
Use separate build directories for concurrent runs because FATE writes reports
and intermediate media under each build.
Upstream's sample mirror changes over time, so save the sync receipt beside
the results when publishing a run.

`targets.tsv` records a verdict for each configured target on each build.
Each build's `summary.json` has the real make exit, counts, missing
references and build errors. `make.log` and the original FFmpeg
`tests/data/fate/*.err` files contain the diagnostics. A prerequisite
failure can leave a selected target with `no-result`. A report left over from
a previous run cannot turn that into a pass. A matching failure on both
builds still makes the command exit nonzero.

FATE uses the comparison specified for each target, including tolerances in
some codec tests. For byte-for-byte comparisons of complete files, both
readers decoding both writers, packet clocks and decoded frames, run the
[paired pipeline checks](../media_check.py) on the same builds. Keep the
pipeline receipt, FATE results and provider build report together when
reporting source coverage.
