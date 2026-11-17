# Task executors

`--enable-libvive-executor` runs FFmpeg's public AVExecutor and VVC's private FFExecutor on [one worker pool](tasks.vive). Both APIs support callbacks that submit more work, worker-local storage, and a caller-only mode that drains the queue without recursive execution.

The public API orders tasks with the application's comparison callback and runs the first ready task. The VVC decoder already knows its priorities. It appends each task to a FIFO bucket in constant time and selects the first nonempty bucket. [buckets.vive](buckets.vive) implements this queue in the VVC object. The native codec supplies its callbacks to libavutil through a small private interface. Both FFmpeg entry APIs retain their original signatures.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-executor
for mode in stock vive; do
  python3 -m avutil.executor.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
  make -C "$w/$mode" SAMPLES="$FATE_SAMPLES" fate-vvc
done
python3 -m avutil.executor.check "$w/stock" "$w/vive"
```

The direct clients compare nested submissions, equal priorities, blocked tasks, priority-bucket FIFO order, three simultaneously active worker-local contexts and allocation refusals. A separate client refuses each allocation and native thread construction step and observes the workers joined and synchronization objects destroyed.
