# MOV and MP4 packet reader

The standalone reader demuxes AVC and AAC-LC tracks from classic and fragmented MOV/MP4. Its FFmpeg-style command copies a mapped track to raw packet data or puts AAC packets in ADTS frames.

The registered FFmpeg demuxer reads sample sizes, 32/64-bit chunk offsets, sync samples and partial-sync samples in Surface. FFmpeg owns the stream's index arrays and lends each new array to the checked row reader. The callback preserves the distinct rules for missing keyframes, repeated atoms, impossible offsets and a short final read. [Sample sizes](registered/README.md) · [Offset and sync tables](index/index.vive) · [Public packet, seek and frame comparisons](index/check.py)

It uses checked Vive for box extents, sample descriptions, sizes, chunk mapping, composition offsets, edit fields, fragment defaults, packet progression and ADTS headers. C owns the packet index, seekable input, forward pipe reads and output files. The linked executable uses libc and the shared file opener.

```sh
vive-mov -f mov -i input.mp4 -map 0:v:0 -c copy -f data video.packets
vive-mov -f mov -i pipe:0 -map 0:a:0 -c copy -f adts pipe:1
vive-mov --probe input.mp4
vive-mov --seek-copy 0 30032 input.mp4
```

Each track has a single AVC (`avc1`/`avc3`) or AAC-LC (`mp4a`) sample description. Classic timing covers `stts`, unsigned and signed `ctts`, sync samples, audio priming, a unit-rate media edit and an optional leading empty edit. Both ordinary and 64-bit chunk offsets and packed sample sizes are supported. Fragmented input uses `trex`, `tfhd`, `tfdt` and `trun`. The streaming reader sends a complete packet as soon as its indexed bytes arrive and reuses its index storage after a fragment. Indexed backward seeks use track ticks.

On Linux, the normal and ASan/UBSan builds each matched **734 packet observations, 584,236 compressed bytes, 294 public libavformat seeks, and 38 stock stream-copy commands**. Eight files contain a 19-picture AVC stream with B pictures, stereo 44.1 kHz AAC where present, alternate track order, tail/fast-start layouts, compact sizes and signed fragment offsets. The checker compares every packet's stream, timestamps, duration, size, file position, key/discard flags and AAC skip/discard samples. It compares payload bytes from FFprobe's packet dumps, then seeks and reads individual payloads against `av_seek_frame`/`av_read_frame`. Changing one checked composition-time instruction changed ten PTS values in the real fragmented input. A held-open input pipe delivered the first 2,467-byte packet before the rest of its fragment or EOF arrived. [Linux results](linux-results.json)

On a pipe with movie metadata at the end, the reader can recover media that fits in the initial 32 KiB, including all three packets of the small tail-moov fixture. With a 45 KiB late header, FFprobe and the Vive probe return zero packets and exit zero with a diagnostic. FFmpeg and the Vive command both create an empty output by default and exit 183 with `-xerror`. FFprobe rejects `-xerror` as an unknown option.

When EOF cuts the second compressed packet in half, both probes expose the 908 available bytes and mark the packet corrupt. The stream-copy commands write 3,375 bytes and exit zero by default. With `-xerror`, they write the first complete 2,467-byte packet and exit 183. All seven damaged metadata and index cases still fail and preserve existing output. The original strict-reader receipt remains above. [File, pipe, default and strict comparisons](compat-results.json)

Additional sample entries, encryption, reference movies, discontinuities, general edit-list trimming, forward seeks, and MOV muxing remain open. The tests compare this standalone profile with FFmpeg's registered demuxer. The clip encoder uses the installed libx264 once to create a deterministic I/P/B input. FFmpeg 8.1.1 creates the final containers and supplies every packet/seek reference. This is a functional comparison on a shared CPU host.

To reproduce, set `STOCK` to the pinned stock FFmpeg 8.1.1 build with MOV, AAC, H.264, raw PCM, ADTS and data support. Set `CORE` to the named compiler/runtime in the results and `ENCODE` to an ffmpeg with libx264.

```sh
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

The combined standalone dispatcher can call `vive_mov_requested` and `vive_mov_command`. Link `movie.c`, `fragments.c`, `reader.c` and `command.c` and export the names in `build.py` with the shared `av_rescale_rnd` symbol. The callable reader delivers borrowed packet bytes only during its synchronous sink callback. Close it with `mov_clear`.

## AAC edit windows and seeks

A unit-rate AAC edit retains up to one second of decoder preroll and ends at the first compressed packet that reaches the edit boundary. The reader preserves skip-sample side data and the discard flags of wholly excluded preroll packets. It handles a cut inside an AAC frame, an empty leading edit and a zero-duration edit. The seek path uses each track's sample index, including FFmpeg’s ordering of equal timestamps and discarded entries. Vive owns the index search. Its single trusted read returns a packet timestamp and two flags from the native index.

Eight edited AAC files matched 594 packet observations, 179,798 payload bytes, 112 public libavformat seeks, and 32 stream copies on normal and ASan/UBSan builds. An 86 ms edit emits six packets. Disabling only the checked end-of-edit decision emits all 143. One longer clip's edit starts at sample 70,003; both readers begin 44,403 samples early and mark 43 priming packets for decoder discard. The separate original AVC/AAC matrix still matches. Edits with several media intervals and general AVC edit trimming remain open. [AAC edit and seek comparisons](aac-edit-linux.json)

```sh
python3 ports/ffmpeg/mov/build.py --native-c "$CORE/.lake/build/bin/nativeC" \
    --runtime "$CORE/runtime" --out "$WORK/edit-mutant" --mutate-aac-edit
python3 ports/ffmpeg/mov/aac_edit_check.py --stock "$STOCK" --app "$WORK/normal/vive-mov" \
    --mutant "$WORK/edit-mutant/vive-mov" --work "$WORK/edit-check" --report "$WORK/aac-edit.json"
```
