# VVC decoder scheduling

Each coding tree unit has ten stages from frame initialization and slice parsing through reconstruction, deblocking, sample-adaptive offset, and adaptive loop filtering. `scheduler.vive` stores each spatial dependency once. It derives readiness counts from those edges, pre-credits neighbors beyond the picture, and dispatches the last credit through FFmpeg’s executor. A running task keeps its worker if the next stage is ready.

The worker handles wavefront entropy propagation, reference-picture listeners, row progress, stage failures, frame admission and drain. Row progress advances over contiguous, complete rows. The worker releases the frame mutex before calling a listener, which can enter another frame. `vvc_reference_rows` computes the row a coding unit needs in a reference picture, including scaled pictures. This package registers and completes the wait. The adapter connects codec primitives, native atomics, synchronization and allocation.

From `ports/ffmpeg`, build FFmpeg 8.1.1 and compare it with the Surface worker. `ARCHIVE` points to the upstream tarball and `SAMPLES` to the FATE corpus.

```sh
python3 -m h26x.vvc_threads.build stock --out /tmp/vvc-threads --archive "$ARCHIVE"
python3 -m h26x.vvc_threads.build vive --out /tmp/vvc-threads --archive "$ARCHIVE"
python3 -m h26x.vvc_threads.check /tmp/vvc-threads/stock /tmp/vvc-threads/vive "$SAMPLES"
make -C /tmp/vvc-threads/vive SAMPLES="$SAMPLES" THREADS=8 fate-vvc
```

The graph probe compares boundary credits, wakeups and the order of real queue submissions with the original scheduler. `check_lifecycle.py` exercises task and listener waits, duplicate or missing CTUs, stage errors, allocation failures, resize and repeated teardown. Unmodified 8.1.1 leaves a freed graph pointer in the frame. Both Surface and `native-frame-owner.patch` clear it for safe retries.
