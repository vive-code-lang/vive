# RF64, BW64 and RIFX

The checked reader exposes 64-bit audio offsets and lengths for RIFF, RF64, BW64 and RIFX. RF64 and BW64 begin with a `ds64` chunk. It carries the outer size, the data size and an optional table for other chunks whose 32-bit sizes are all ones. The strict reader resolves repeated table IDs by occurrence, checks each extent and consumes odd-byte padding independently. It ignores BW64’s reserved dummy word. [Checked reader](../wav_container.vive) · [EBU Tech 3306](https://tech.ebu.ch/files/live/sites/tech/files/shared/tech/tech3306v1_1.pdf) · [ITU-R BS.2088-2, §§3–4](https://www.itu.int/dms_pubrec/itu-r/rec/bs/R-REC-BS.2088-2-202511-I%21%21PDF-E.pdf)

The public strict reader `wav_demux_info` returns the format tag, channels, rate, block alignment, speaker mask, data offset, sample byte count and a big-endian flag. A strict RIFX reader can pass its samples to `wav_swap_pcm` to obtain little-endian integer PCM. The checked strict writers `wav_rf64_header` and `wav_rifx_header` produce native container headers. A size of `UINT64_MAX` requests an open stream. [Writers](../wav_wide_mux.vive)

## FFmpeg compatibility

The default command follows FFmpeg 8.1.1’s observable choices. `wav_ffmpeg_info` and `wav_ffmpeg_pipe_info` return encoded packet bytes, including any partial last packet. `wav_ffmpeg_audio_info` returns complete samples for decoding. The streaming host uses the same checked format and chunk-size rules. The optional `wav_strict_stream_audio` entry exposes strict semantics to a caller with an open input descriptor. [Streaming adapter](../wav_stream.c)

| Input | FFmpeg 8.1.1 default | Strict API |
| --- | --- | --- |
| RF64 saved by the stock writer with three mono U8 samples | The writer counts its pad in `ds64.dataSize`, so the decoder emits four samples. | Uses the valid sample count to exclude the single pad. |
| Three mono S24 samples from the same writer | The packet is 10 bytes. Nine bytes encode three samples. | Returns exactly the nine sample bytes. |
| An unpatched RF64 pipe whose `ds64` sizes are zero | Emits no audio, even if complete PCM follows. | Reads complete PCM frames to physical EOF, and rejects an incomplete last frame. |
| An empty stock RF64 file with the high bit set in the sample count | The registered demuxer refuses the negative signed count. | Returns zero samples from the declared empty data chunk. |
| A big-endian RIFX PCM16/24/32 file | Reads big-endian framing but treats the sample payload as little-endian. | Reports big-endian samples. The conversion reverses each sample independently. |
| RF64 table and outer-size disagreements | Stock ignores the outer size and optional size table, and stops at the physical data boundary. A pipe cannot recover data encountered before its format. | Verifies the outer bound and table. It can retain finite, out-of-order data until the format arrives. |

The command accepts `-rf64 never`, `always` and `auto` for integer PCM, A-law and μ-law. Auto reserves a `ds64`-sized JUNK chunk in small files and switches to RF64 when the final RIFF size exceeds 32 bits. The stock muxer writes a data pad only while the data size is below `UINT32_MAX`. Above that threshold, even a seekable odd-sized RF64 file has no physical pad. A G.711 file records its sample count in `fact`; RF64 uses a sentinel there and carries the count in `ds64`. An unseekable G.711 output omits `fact`. The explicit strict writers retain ordinary RIFF padding. [Command header](output.vive) · [Pinned muxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/wavenc.c) · [Pinned demuxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/wavdec.c)

Use `-bitexact` on both commands for reproducible container bytes. Stock otherwise includes its Lavf version in an optional LIST/ISFT tag. Vive emits the metadata-free header. An explicit `-rf64 never` also selects the stock unseekable header for small S16/G.711 output. Without the option, the earlier S16/G.711 command profile can write a finite header to stdout when the input length is known.

## Replay

```sh
python3 ports/ffmpeg/wave/wide_check.py \
    --native-c core/.lake/build/bin/nativeC \
    --reference /path/to/stock/ffmpeg --stock-build /path/to/stock \
    --cli /path/to/vive-ffmpeg --large-cli
```

The stock build is FFmpeg 8.1.1 with the raw integer formats and WAV muxer/demuxer enabled. The checker runs 96 byte-exact stock header/data comparisons and 24 canonical strict RF64/BW64 outputs, verifies both reader policies on real RF64 and RIFX inputs, and runs the stream adapter under ASan/UBSan. The public command adds 48 seekable/pipe outputs, including six-channel PCM24 and both G.711 laws. Two sparse inputs place six PCM bytes beyond 4 GiB. With `--stock-build`, the registered AVFormat muxer writes 15 logical streams near and across the 4 GiB threshold through a custom seekable sink. `--large-cli` writes and compares the complete outputs of both public commands and needs 9 GB of temporary disk. Omit this flag for a smaller replay; supply a sanitizer-built CLI to run the public cases under ASan/UBSan. [Release results](wide_results.json) · [Sanitizer results](wide_sanitized.json) · [Replay](wide_check.py) · [Registered mux control](large_stock.c)

The ordinary checker accepts `--cli` for the standalone command and `--stock-build` for the seekable counting-sink comparison. Use `--large-cli` only when intentionally running the complete outputs larger than 4 GiB; that path needs about 9 GB of temporary disk. Omitting it still runs the ordinary wide-container cases.
