# VP codec configuration

FFmpeg writes the same 12-byte vpcC record to MP4 and to the VideoToolbox decoder. [config.vive](config.vive) defines that wire layout, the mapping from chroma subsampling and chroma location, and the VP9 profile, bit depth and level rules. The MP4 path can recover missing profile or depth from a coded frame. The VideoToolbox decoder already has the parsed frame header.

Enable `--enable-libvive-vpcc` in the FFmpeg build. The adapter binds FFmpeg pixel descriptors and AVIO, or CoreFoundation when VideoToolbox is enabled.

```sh
python3 ports/ffmpeg/vp9/config/check.py \
  --stock /tmp/stock --vive /tmp/vive --samples /path/to/fate/vp9-test-vectors \
  --work /tmp/vpcc-check --videotoolbox
```

The public API probe compares inferred fields, wire bytes and refusal behavior. The media check remuxes every source to fragmented MP4. On a supported Mac, `--videotoolbox` also opens the registered VP9 decoder with a VideoToolbox device, transfers each CoreVideo frame in its native downloadable format and compares its visible planes. The [session-property probe](../../vt_bitstream/tests/hardware/) asks Apple whether the decoder used hardware for each delivered frame. The work directory records frame counts, hardware counts and errors for every file.
