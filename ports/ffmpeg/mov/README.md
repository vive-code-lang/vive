# MOV and MP4 packet reader

The standalone reader demuxes AVC and AAC-LC tracks from classic and fragmented MOV/MP4. Its FFmpeg-style command copies a mapped track to raw packet data or puts AAC packets in ADTS frames.

For the registered FFmpeg path see [sample sizes and clocks](registered/README.md), [audio atoms](sound/README.md), [QuickTime channel layouts](chan/README.md) and [MPEG-4 descriptors](descriptors/README.md). The demuxer reads sample sizes, 32/64-bit chunk offsets, sync samples and partial-sync samples in Surface. FFmpeg owns the stream's index arrays and lends each new array to the checked row reader. The callback preserves the distinct rules for missing keyframes, repeated atoms, impossible offsets and a short final read. [Sample sizes](registered/README.md) · [Offset and sync tables](index/index.vive) · [Public packet, seek and frame comparisons](index/check.py)

## Inspect a standalone movie

The standalone reader uses checked Vive for box extents, sample descriptions, sizes, chunk mapping, composition offsets, edit fields, fragment defaults, packet progression and ADTS headers. C owns the packet index, seekable input, forward pipe reads and output files. The linked executable uses libc and the shared file opener.

Use `STOCK` and `WORK` from the [build guide](../libraries.md#choose-the-build).
Create a short AAC movie with stock FFmpeg, then inspect and copy its audio
with `vive-mov`.

```sh
python3 ports/ffmpeg/mov/build.py --out "$WORK/normal"
app="$WORK/normal/vive-mov"
printf '\001\000\377\377' > "$WORK/in.s16le"
"$STOCK/ffmpeg" -v error -f s16le -ar 48000 -ac 1 -i "$WORK/in.s16le" -c:a aac "$WORK/two.mp4"
"$app" --probe "$WORK/two.mp4"
"$app" -f mov -i "$WORK/two.mp4" -map 0:a:0 -c copy -f adts "$WORK/copy.aac"
"$STOCK/ffmpeg" -v error -i "$WORK/two.mp4" -map 0:a:0 -c copy -f adts "$WORK/ref.aac"
cmp "$WORK/copy.aac" "$WORK/ref.aac"
```

The `S` line identifies stream 0 as AAC with 48,000 ticks per second.
Each `P` line gives the stream index, PTS, DTS, duration, size, position,
flags and skip counts. `cmp` exits 0 on matching ADTS bytes. For an
indexed file, `--seek STREAM TICK INPUT` reports one packet and
`--seek-copy STREAM TICK INPUT` writes its payload. [Probe fields](probe.c)

Each track has a single AVC (`avc1`/`avc3`) or AAC-LC (`mp4a`) sample description. Classic timing covers `stts`, unsigned and signed `ctts`, sync samples, audio priming, a unit-rate media edit and an optional leading empty edit. Both ordinary and 64-bit chunk offsets and packed sample sizes are supported. Fragmented input uses `trex`, `tfhd`, `tfdt` and `trun`. The streaming reader sends a complete packet as soon as its indexed bytes arrive and reuses its index storage after a fragment. Indexed backward seeks use track ticks.

## Compare packets and seeks

In the retained Linux comparison, the normal and ASan/UBSan builds each matched **734 packet observations, 584,236 compressed bytes, 294 public libavformat seeks, and 38 stock stream-copy commands**. Eight files contain a 19-picture AVC stream with B pictures, stereo 44.1 kHz AAC where present, alternate track order, tail/fast-start layouts, compact sizes and signed fragment offsets. The checker compares every packet's stream, timestamps, duration, size, file position, key/discard flags and AAC skip/discard samples. It compares payload bytes from FFprobe's packet dumps, then seeks and reads individual payloads against `av_seek_frame`/`av_read_frame`. Changing one checked composition-time instruction changed ten PTS values in the real fragmented input. A held-open input pipe delivered the first 2,467-byte packet before the rest of its fragment or EOF arrived. [Linux results](linux-results.json)

For pipe input with movie metadata at the end (a trailing `moov` box),
the standalone reader retains up to 32 KiB of early media. When the
metadata arrives too late, it can report the streams and return zero
packets with a `partial file` diagnostic. The retained 45 KiB fixture
had this result in both readers. Stock FFprobe’s result depends on how much data it buffers. In a Linux
comparison of the same 45,549 bytes, FFprobe returned zero packets with
an 8 KiB pipe and 58 with a 64 KiB pipe. The latter causes `check.py` to
report a difference on `tail.mp4`. Use a seekable file or move the metadata before the media
for reliable packet extraction. [Pipe reader](reader.c)

When EOF cuts the second compressed packet in half, both probes expose the 908 available bytes and mark the packet corrupt. The stream-copy commands write 3,375 bytes and exit zero by default. With `-xerror`, they write the first complete 2,467-byte packet and exit 183. All seven damaged metadata and index cases still fail and preserve existing output. The original strict-reader receipt remains above. [File, pipe, default and strict comparisons](compat-results.json)

Additional sample entries, encryption, reference movies, discontinuities, general edit-list trimming, forward seeks, and MOV muxing remain open. The tests compare this standalone profile with FFmpeg's registered demuxer. The clip encoder uses the installed libx264 once to create a deterministic I/P/B input. FFmpeg 8.1.1 creates the final containers and supplies every packet/seek reference. This is a functional comparison on a shared CPU host.

To reproduce, set `STOCK` to the pinned stock FFmpeg 8.1.1 build with MOV, AAC, H.264, raw PCM, ADTS and data support. Set `ENCODE` to the absolute path of an FFmpeg with libx264. Use a compiler with ASan and UBSan runtimes for the sanitizer build.

```sh
CORE="$PWD/core"
for profile in normal san mutant; do
    case "$profile" in normal) flag="";; san) flag=--sanitize;; mutant) flag=--mutate-cts;; esac
    python3 ports/ffmpeg/mov/build.py --native-c "$CORE/.lake/build/bin/nativeC" \
        --runtime "$CORE/runtime" --out "$WORK/$profile" $flag
done
for profile in normal san; do
    python3 ports/ffmpeg/mov/check.py --stock "$STOCK" --app "$WORK/$profile/vive-mov" \
        --mutant "$WORK/mutant/vive-mov" --seed-encoder "$ENCODE" \
        --work "$WORK/test-$profile" --report "$WORK/$profile.json"
done
```

For a native caller, `mov_read` lends packet bytes during the synchronous sink callback. Close the reader with `mov_clear`. [Reader interface](mov.h)

## AAC edit windows and seeks

A unit-rate AAC edit retains up to one second of decoder preroll and ends at the first compressed packet that reaches the edit boundary. The reader preserves skip-sample side data and the discard flags of wholly excluded preroll packets. It handles a cut inside an AAC frame, an empty leading edit and a zero-duration edit. The seek path uses each track's sample index, including FFmpeg’s ordering of equal timestamps and discarded entries. Vive owns the index search. Its single trusted read returns a packet timestamp and two flags from the native index.

Eight edited AAC files matched 594 packet observations, 179,798 payload bytes, 112 public libavformat seeks, and 32 stream copies on normal and ASan/UBSan builds. An 86 ms edit emits six packets. Disabling only the checked end-of-edit decision emits all 143. One longer clip's edit starts at sample 70,003; both readers begin 44,403 samples early and mark 43 priming packets for decoder discard. The separate original AVC/AAC matrix still matches. Edits with several media intervals and general AVC edit trimming remain open. [AAC edit and seek comparisons](aac-edit-linux.json)

```sh
python3 ports/ffmpeg/mov/build.py --native-c "$CORE/.lake/build/bin/nativeC" \
    --runtime "$CORE/runtime" --out "$WORK/edit-mutant" --mutate-aac-edit
python3 ports/ffmpeg/mov/aac_edit_check.py --stock "$STOCK" --app "$WORK/normal/vive-mov" \
    --mutant "$WORK/edit-mutant/vive-mov" --work "$WORK/edit-check" --report "$WORK/aac-edit.json"
```
