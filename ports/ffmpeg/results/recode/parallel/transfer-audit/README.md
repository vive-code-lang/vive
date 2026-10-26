# Native frame exchange and shutdown audit

The replay runs the command’s [parallel launcher](../../../../recode/parallel.c) with deterministic producer and consumer callbacks. The launcher creates the decoder pthread, transfers whole `AVFrame *` descriptors through its actual capacity-one cell, handles cancellation, and joins before releasing job state. The callbacks allocate real FFmpeg frames with three independently retained YUV planes. At each receive or refused offer they check the original descriptor, all three pixel pointers, `AVBufferRef` objects and backing buffers, pixel values and timestamps. Release callbacks check that every plane and every shell is retired exactly once.

The six exchange schedules cover nine-frame FIFO delivery, cancellation of a full cell, a source error after three offered frames, cancellation before startup, empty EOF, and a sink error with three live pictures. In the last case, the consumer holds frame zero, the cell holds frame one, and the producer is waiting to offer frame two. A seventh case injects `EINVAL` from `pthread_join` while the decoder still has work. It checks that the decoder can access the open cancellation pipe after the failed join and that the parent only reports failure once the child finishes. Failed jobs leave both host results untouched.

Run the immutable application revision with a configured FFmpeg 8.1.1 build that includes `ffprobe` and its static libraries. The `--revision` option needs only the local Git object. Omit it to check the current working files.

```sh
python3 ports/ffmpeg/results/recode/parallel/transfer-audit/check.py \
  --ffmpeg-build "$FFMPEG_BUILD" --revision c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3 \
  --sanitizer address
python3 ports/ffmpeg/results/recode/parallel/transfer-audit/check.py \
  --ffmpeg-build "$FFMPEG_BUILD" --revision c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3 \
  --sanitizer thread
```

The [macOS receipts](macos-arm64/run.json) and [independent Linux receipts](linux-x86_64/run.json) contain seven raw outcomes per sanitizer, plus the exact compiler, linker and executable argv, exit status, stdout and stderr with portable path tokens. Use `--receipt FILE` to capture these records on a new run. A terminal reason of −1 means the encoder callback closed before receiving a terminal status. The sanitizer instruments the launcher and the callback harness. The FFmpeg libraries retain their supplied build configuration. The native audit exercises the command’s real transfer and shutdown implementation. The [checked transfer experiment](../../../../recode/experiments/transfer/README.md) independently tests the Values ownership boundary. Media and timing comparisons use the full command.
