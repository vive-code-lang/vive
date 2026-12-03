# Matroska blocks

The `mkv-block-reader` provider executes the registered demuxer's Block and
SimpleBlock handling. Surface selects the track, extends the signed relative
timecode, updates seek indexes, applies keyframe rules and asks the shared
lace reader for the frame boundaries. It then dispatches each frame with its
share of the block duration. The parser retains borrowed input for ordinary
frames and transfers decoded allocations to the receiving packet.
[Block dispatch](block.vive) · [Clock and duration](timing.vive)

The native unsigned conversion in the standard library preserves the target
behavior of FFmpeg's binary64 track clock. A malformed NaN track scale or
an overflowing timecode can produce different timestamps on different
machines. The qualification compares against stock FFmpeg on the same host.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/block_reader/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/blocks" --report "$WORK/blocks.json"
```

The comparison covers all four lacing modes, discarded sample padding,
header stripping, signed relative times, fractional scales and clocks outside
the unsigned range. [Frame publication](../frame_output/) consumes each ordinary frame.
