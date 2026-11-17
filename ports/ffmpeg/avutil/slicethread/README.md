# Shared slice workers

`--enable-libvive-slicethread` sends the registered `avpriv_slicethread_create`, `execute` and `free` calls to [slices.vive](slices.vive). Both codecs and filters use this pool. Each active runner takes one distinct starting job. It then claims more work from a shared atomic counter. The creating thread can run the optional main callback or participate in slice work. The last runner wakes the creator.

Surface owns worker creation, wakeup, completion and partial teardown. The [adapter](slicethread_adapter.h) provides FFmpeg's callback ABI, allocation, atomics and platform thread primitives. FFmpeg's no-thread build retains its unavailable result.

Set `FFMPEG_ARCHIVE` to the pinned FFmpeg 8.1.1 source archive. Build a matched pair and test the shared C entry points from the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-slice-pool
for mode in stock vive; do
  python3 -m avutil.slicethread.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
done
python3 -m avutil.slicethread.check "$w/stock" "$w/vive"
```

The check verifies that every job runs exactly once, the first job identifies its runner, and the creating thread performs its assigned work. It also refuses each mutex, condition and thread creation in turn and compares the cleaned-up state with stock FFmpeg.
