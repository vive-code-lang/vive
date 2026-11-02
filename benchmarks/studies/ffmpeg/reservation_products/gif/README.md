# Registered GIF and TIFF benchmarks

These studies follow an image through the same FFmpeg 8.1.1 dictionary, codec, parser, demuxer and muxer registrations used in the original experiments. The direct LZW jobs time the dictionary call on preformed byte rows. The resident jobs reuse a native client and measure the registered operation. The command jobs start FFmpeg or FFprobe and consume its complete output.

Build a family once, then run its default jobs or choose a particular scope.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build gif-lzw \
    --archive /path/to/n8.1.1.tar.gz --cache /path/to/cache --jobs 8
./benchmarks/bench study ffmpeg-port-gif-lzw -- --cache /path/to/cache
./benchmarks/bench study ffmpeg-port-gif-lzw -- --cache /path/to/cache \
    --job tiff-generated-decode-full --rounds 9 --cpu 2 --artifacts /path/to/run
```

The first media setup fetches the original FATE GIF/TIFF inputs and generates the small movies and palette histories. Supply an existing FATE directory with `--input fate=/path/to/fate`. The runner prepares inputs and compares complete observations before starting its rotated samples. Warm runs use the cached SDK, products and inputs.

| Study suffix | Original operation and controls |
| --- | --- |
| `gif-lzw` | Decode and encode the four original/generated GIF and TIFF row pools, including the two TIFF floating-point fixtures. Compare upstream LZW, the first checked dictionary and the eight-byte-tail dictionary. The native allocation probe records decoder and encoder context sizes. Whole GIF commands have their own rows. |
| `gif-images` | Decode and encode with the registered image codec. Pristine, checked LZW only and checked image registration separate the dictionary from the image implementation. Release frames immediately or keep three outstanding. |
| `gif-lifecycle` | Exercise the selected frame and packet lifetime implementation against its predecessor and pristine FFmpeg. Compare the complete decoded pixels or encoded packets, including the retained-frame cases. |
| `gif-alpha` | Encode the standalone-frame fixture through file and pipe, then decode its complete packet sequence to BGRA and count incorrect alpha values. The earlier image implementation has its own comparison. |
| `gif-palette` | Run twelve 320×180 PAL8 frames for each solid, sparse, unused, stable and animated palette history. Repaired C and selected Vive produce the expected pixels. Results for the earlier provider preserve its incorrect-pixel count. |
| `gif-demux` | Measure header scans and raw or parsed packets through seekable and streaming AVIO. Retain stream metadata and every emitted packet. Full FFprobe file and pipe commands exercise the same registrations. |
| `gif-parser` | Feed 4,096-, 255-, seven- and one-byte fragments into the public AVParser. The corrected C, incremental parser and short-input specialization share packet and timing observations. Pristine parsing has separate rows where its packet behavior differs. |
| `gif-mux` | Pass 226 original packets through the registered muxer and remux the five movies through files and pipes. Compare repaired C, external Vive, duration correction, controller and inline controller. The duration change originally supplied a correctness test. |

The Linux receipts retain the raw per-arm samples and complete observed byte counts from two nine-round rotations on an Intel Xeon Platinum 8573C with Clang 18.1.3. The eight studies account for 9,396 measured processes. Their archived historical trials are stored separately. Each family includes its source pins, controls and fresh qualification.

The chunked dictionary decoded the original GIF rows in 0.825× and 0.823× the stock time. It took 1.083× and 1.103× on generated GIF and 1.193× and 1.186× on generated TIFF. Decoder state requests were 16,480 bytes for stock, 20,520 for the first checked dictionary and 53,296 for the chunked dictionary. The checked encoder requested 32,808 bytes versus 197,016 for stock.

On the complete `tc217` held decode, checked LZW alone took 1.249× and 1.241× stock with immediate release. Adding the image registration took 1.326× and 1.330×. Keeping three frames narrowed those ratios to 1.103×/1.101× and 1.147×/1.160×. On Newton’s Cradle, the checked image registration took 0.825× and 0.827× stock.

The short-input parser brought the one-byte case from 1.181×/1.166× corrected C to 1.033×/0.995×. The inline muxer took 1.106×/1.124× corrected C for the repeated 226-packet operation. Its complete five-movie pipe commands took 1.000×/0.993×. On the standalone alpha fixture, the prior image implementation produced 98,688 incorrect values. Repaired C and the selected provider both produced zero.

The historical registrations use their original checked stages and matched C controls. The public compiler comparison rebuilds 32 exports from the same GIF and TIFF sources with each issuer, links them into FFmpeg, and checks all output bytes for 64 cases. Two nine-round windows contributed 3,456 measured processes. Of 32 provider objects, 28 have identical machine instructions. Canvas copy, row paint, canvas preparation and subblock writing changed.

TC217 parsed demux took 1.065× and 1.084× the pre-unification time. Both issuers executed exactly 4,999,357 instructions in `av_read_frame` and 355,521 in `avformat_open_input`. None of the four changed image exports ran in that workload. The complete process differed by 14 instructions and produced 192,901 identical bytes.

The held TC217 image uses three of those exports. Sending its packets executed 16,077,036 instructions before unification and 20,859,507 after. Canvas copying contributed 4,497,370 additional instructions, row painting 260,031 and canvas preparation 25,070. These account for the complete increase. Receiving frames executed 117,640 instructions on both issuers. The held elapsed measurements improved despite the increase in instructions.

Run `./benchmarks/bench study ffmpeg-port-gif-unification` for elapsed measurements, or `./benchmarks/bench study ffmpeg-gif-unification-instructions` for marked guest instructions. The latter accepts `-- --all` to include the complete parsed process and both packet and frame API calls. [Paired clocks](unification/comparison.json.gz) · [Object sections](unification/object-sections.json) · [Marked instructions](unification/marked-instructions.json)

[Provider sources and provenance](sources/README.md)
