# macOS AudioToolbox audio decoders

FFmpeg exposes 15 named decoders through Apple's AudioConverter. The [Surface callbacks](callbacks.vive) handle opening, lazy creation on the first packet, AAC side data, packet submission, drain, delayed timestamps, frame publication, flush and teardown. The [stream procedures](decoder.vive) handle codec and sample format selection, AAC descriptor serialization, channel-label validation and ordering, and interleaved PCM copies. The native adapter projects FFmpeg frames and packet references, calls FFmpeg's MPEG audio and AC-3 header readers and invokes the real Core Audio framework. Apple's installed software supplies the actual decoder for each format.

Build on macOS using a compiled Vive Core and the pinned FFmpeg 8.1.1 archive.

```sh
python3 ports/ffmpeg/audiotoolbox/build.py stock --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/audiotoolbox/build.py vive --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/audiotoolbox/check.py --build "$OUT" --out "$OUT/results" \
    --samples "$FATE_SAMPLES" --input "qdmc=$QDMC_MOV"
```

The check generates local encoded streams and accepts original recordings for the remaining decoders. The QDesign Music input used here was `slick.mov` from FFmpeg's [QDMC sample collection](https://samples.ffmpeg.org/A-codecs/QDMC/). Each result records the process exit, emitted PCM bytes and differences. Its libavcodec client also exercises 16- and 32-bit output requests, delayed configuration, refused allocation, truncated packets, flush and a frame retained past decoder teardown.

On Apple M5 Max, both builds registered all 15 names. Twelve produced nonempty PCM. Eleven of those matched byte-for-byte. AAC differed by one least significant bit in 50 of 49,152 signed samples. Instrumenting the real AudioConverter showed that its returned buffer already contained the difference. Surface copied it byte-for-byte, and the stream descriptions and AAC cookie matched the stock inputs. The AMR-NB clip produced no PCM on either build. The two QDesign decoders returned the same host header-parse error on their original inputs. The independent software QuickTime IMA decoder and the original AudioToolbox decoder also produced identical 1,058,560-byte stereo PCM from FFmpeg's upstream IMA test.
