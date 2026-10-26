# Video-to-QOI image pipe

The public `vive-ffmpeg` matched pinned stock FFmpeg on all 70 packets compared across 14 file, pipe, filter and frame-limit cases on macOS arm64. The oracle separately decoded every emitted packet and compared its pixels to the authored RGB frames. It consumed QOI opcodes until the declared number of pixels was reached, then checked the eight-byte footer at that position. The ordinary and ASan/UBSan runs produced the same functional records. [Independent checker](../../../transcode/qoi_check.py) · [Ordinary run](macos-arm64.json) · [Sanitized run](macos-arm64-sanitized.json)

| Complete input | Frames | QOI bytes | Bytes with `hflip` | Encoder input stride, plain / flipped |
| --- | ---: | ---: | ---: | ---: |
| 37×23 RGB24 QTRLE with PCM, keys, partial-line deltas and duplicates | 13 | 35,904 | 35,874 | 144 / 111 |
| 5×3 bottom-up RGB24 QuickTime, with a nonzero padding byte in each row | 3 | 246 | 246 | −16 / 15 |

The QTRLE output exercised RGB, INDEX, DIFF, LUMA and RUN opcodes. All 13 frames arrived in the expected order. The first 3,186-byte packet was readable from stdout while the input pipe remained open with 4,096 MOV bytes withheld. The reordered MPEG-4 control contained seven B pictures and decoded natively to YUV420P. Stock converted its 12 pictures to RGB for QOI. Vive returned an error before invoking the encoder. A reordered native RGB24 decoder input was not qualified.

**Stream properties.** Stock and Vive wrote colorspace 0 for BT.709 and 1 for linear RGB. When three PNG frames changed transfer midstream, each QOI packet retained the first frame's flag in both input orders, with and without `hflip`. On a 5×3 → 3×5 → 5×3 input, stock scaled all three outputs to 5×3. Vive preserved the first packet and refused the second frame before encoding it. The complete checked prefixes were 80 bytes plain and 82 bytes flipped.

**Output failures.** A real file-size limit admitted exactly two complete packets totaling 6,258 bytes. The checked encoder completed a third packet, then the kernel rejected the write with `EFBIG`. A closed pipe rejected the first completed packet with `EPIPE`. The resource traces balanced in both cases. A deliberately short destination made the checked encoder refuse its second frame, leaving the first packet intact. A truncated MOV produced the same five complete frames as stock. Without `-y`, both programs preserved an existing file. Stock reported that it already existed and exited 0, while Vive exited 1.

The capture manifest maps 20 stock and public output names per run to 12 distinct streams totaling 5,455 compressed bytes. All corresponding ordinary and sanitized captures matched. Stock decoded each retained stream and returned the same RGB bytes as the independent opcode decoder. [Stream manifest](streams.json)

## Replay

The application and checker came from Git revision `e8fa3ab15fe8870058a99dba674c7db2ae39c569`. The Core compiler and paired built-in FFmpeg libraries came from `fc65c01c0218edebe81aa1181edcd720a85448f2`. Both used FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Sanitizers covered the generated Vive and client C. The FFmpeg archives retained their original build flags.

```sh
revision=e8fa3ab15fe8870058a99dba674c7db2ae39c569
archive=.research-cache/ffmpeg/releases/$revision
suite=.research-cache/ffmpeg/vive-media-reverse-builtin
check=$archive/ports/ffmpeg/transcode/qoi_check.py
out=ports/ffmpeg/results/transcode/qoi

python3 "$check" --stock-build "$suite/stock" --ffmpeg-build "$suite/vive" \
    --public "$archive/public/vive-ffmpeg" --diagnostic "$archive/diagnostic/vive-ffmpeg" \
    --source-revision "$revision" --retain-streams "$archive/qoi-samples" --report "$out/macos-arm64.json"
python3 "$check" --stock-build "$suite/stock" --ffmpeg-build "$suite/vive" \
    --public "$archive/public-sanitized/vive-ffmpeg" --diagnostic "$archive/diagnostic-sanitized/vive-ffmpeg" \
    --source-revision "$revision" --sanitize --retain-streams "$archive/qoi-samples-sanitized" \
    --report "$out/macos-arm64-sanitized.json"
```
