# Audio cross-correlation

`axcorrelate` compares sliding windows from two planar float or double input
streams. [The checked sample worker](window.vive) implements the three FFmpeg
algorithms. `slow` compares samples around their window means. `fast` uses the
uncentered dot product and both signal powers. `best` derives the centered
correlation from rolling sums. Each channel keeps its own means and powers at
the negotiated sample precision.

[The activation procedure](frames.vive) buffers both inputs and emits the
samples whose windows are complete. On the first input status it adds one
window of silence to both FIFOs, drains the overlap, and forwards EOF with the
next output timestamp. The native adapter supplies FFmpeg's FIFO, frame, link
and format operations and stores each channel's five rolling sums together.

Run the registered comparison with FFmpeg's pinned 8.1.1 archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.correlation.build stock --out /tmp/correlation --archive ffmpeg.tar.gz
python3 -m avfilter.correlation.build vive --out /tmp/correlation --archive ffmpeg.tar.gz
python3 -m avfilter.correlation.check /tmp/correlation/stock/ffmpeg /tmp/correlation/vive/ffmpeg
cc ports/ffmpeg/avfilter/correlation/check_activate.c /tmp/correlation/link/libvive_correlation.a -o /tmp/correlation/check-activate
/tmp/correlation/check-activate
```

The activation test injects FIFO and frame allocation failures during normal
processing and EOF padding. The public graph and CLI comparisons exercise the
real registered filter.
