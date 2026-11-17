# ADTS AAC muxer

The [Surface muxer](mux.vive) parses AudioSpecificConfig, writes seven-byte ADTS frame headers, and queues a program configuration element (PCE) when the layout is carried in-band. A nonempty packet consumes the queued PCE. An empty packet leaves both the PCE and new-extradata side data alone. A stream without configuration can pass through already framed AAC packets. FFmpeg supplies borrowed packet buffers, owned codec parameters, optional ID3v2 and APEv2 tag serialization, and AVIO writes. [Shared ASC](../../asc.vive) · [Shared PCE](../../pce.vive) · [FFmpeg adapter](adts_mux_adapter.h)

FFmpeg 8.1.1 admits a total frame length of 8,192 and writes zero into its 13-bit length field. It also accepts four-bit channel configurations above seven; encoded configuration 11 becomes configuration 3 and sets the adjacent private bit. The muxer rejects both unrepresentable values before writing a packet. A failed configuration retains the previous profile and layout, and a successful explicit layout clears any earlier pending PCE. The [native fallback](native-wire-fields.patch) implements the same corrections.

Build the checked archive using `aac.containers.adts_mux.build.library` through the FFmpeg media build. Apply the provider and native patches for the checked arm and configure with `--enable-libvive-aac-adts-mux --enable-muxer=adts`. Apply only the native correction to the independent native control. The original arm uses pristine FFmpeg 8.1.1.

```sh
python3 ports/ffmpeg/aac/containers/adts_mux/check.py "$original" "$corrected_native" "$checked" "$fate_samples"
```

The public AVFormat probe exercises configuration failures, allocation refusal, delayed extradata, PCE mixdown and comment syntax, direct and buffered AVIO failures, and field-size boundaries. Packet-copy commands compare complete ADTS output and decoded PCM for stereo, PCE stereo, 5.1-channel SBR and an already framed input. The eight upstream AAC encoder FATE recipes also exercise ADTS muxing and decoding. Their `TRANSCODE` make predicate requires `rawvideo` and `pcm_s16le` encoders and the `framecrc` muxer.
