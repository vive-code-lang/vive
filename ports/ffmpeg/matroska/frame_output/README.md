# Matroska frame publication

With `--enable-libvive-mkv-frame-output`, Surface transfers a Matroska frame
to its output packet, applies WavPack and ProRes reconstruction when needed,
attaches block additions and skip-sample side data, sets timestamps and queues
the packet. Empty frames can still carry side data. The existing buffer
provider retains the parent block or adopts a decoded allocation. [Frame and
side-data policy](packet.vive) · [Buffer ownership](../frames/) · [Block reader](../block_reader/)

The public comparison exercises regular and strict demuxing, empty packets,
declared and undeclared additions, WebM metadata and positive and negative
sample padding through both files and pipes.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/frame_output/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/frames" --report "$WORK/frames.json"
```
