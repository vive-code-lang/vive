# AAC decoder configuration and channel layout

The `aac-layout` provider implements the AAC decoder's setup and frame routing in Surface. FFmpeg calls it from the floating-point AAC, fixed-point AAC and LATM decoders.

[ASC](asc.vive) interprets General Audio and Enhanced Low Delay configuration. It calls the MPEG-4 AudioSpecificConfig reader, the AAC program-configuration-element reader and the USAC decoder at their usual interfaces. [Channel ordering](order.vive) identifies speaker positions, sorts elements and handles the 22.2 layout. [Element mapping](mapping.vive) chooses default layouts and maps stream element tags to active channels. [Frame storage](storage.vive) allocates or releases elements, redirects their samples into the AVFrame planes and retains the configuration used to recover after a failed trial. [Lifecycle](lifecycle.vive) initializes transforms, flushes frames and closes the decoder.

The adapter retains FFmpeg's AVFrame, AVChannelLayout, SBR, transform and reference-counted storage APIs. `--enable-libvive-aac-layout` enables this package. Enable `aac-parser`, `aac-classic` and `usac` alongside it for their shared low-level syntax workers.

To build and compare against the pinned FFmpeg source, run these commands from the repository root.

```sh
for variant in stock vive; do
    python3 ports/ffmpeg/aac/layout/build.py "$variant" --archive "$FFMPEG_TAR" --out "$WORK"
    make -C "$WORK/$variant" fate-aac SAMPLES="$FATE_SAMPLES"
done
python3 ports/ffmpeg/aac/frame/check.py --stock "$WORK/stock" --vive "$WORK/vive" --out "$WORK/pcm"
python3 ports/ffmpeg/aac/layout/tests/storage.py "$WORK/stock" "$WORK/vive" --sanitizers
```

The [frame comparison](../frame/check.py) compares decoded PCM, channel layout and packet errors. The [storage probe](tests/storage.py) follows live buffer identities through trial configuration, rollback, allocation failure and retry. The [ASC](tests/asc.py) and [channel](tests/channels.py) probes also exercise bit positions, diagnostics and partial updates on malformed inputs.
