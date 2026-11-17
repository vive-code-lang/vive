# Filter graph workers

`--enable-libvive-filter-threads` runs a filter graph's worker selection and job dispatch in Surface. [graph.vive](graph.vive) binds a caller-supplied executor or creates the graph's slice pool. [filter.vive](filter.vive) chooses the per-filter executor and runs the serial job loop. [pool.vive](pool.vive) owns pool acquisition and teardown. If the pool cannot supply more than one worker, the graph runs serially.

The filter callback receives its context, argument, job index and total count. Its caller can supply a per-job result buffer. The [shared slice pool](../../avutil/slicethread/README.md) handles worker tickets and wakeup.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-filter-threads
for mode in stock vive; do
  python3 -m avfilter.threads.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
  make -C "$w/$mode" SAMPLES="$FATE_SAMPLES" fate-filter-transpose
done
python3 -m avfilter.threads.check "$w/stock" "$w/vive"
```

The direct checks create graphs with serial execution, automatic workers, fixed thread counts and a custom executor. They compare return values, result buffers, and subsequent filters after the application changes its executor. The factory check exercises worker creation failure and single-worker fallback.
