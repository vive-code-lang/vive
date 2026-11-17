# RealMedia SIPR reordering

RealMedia, IVR and Matroska use the same function to reorder a SIPR
superpacket before exposing its codec packets. The Surface provider swaps the
specified nibble groups in place. It retains the original RealMedia function
signature and the four-byte codec-flavor metadata table at the native ABI.
[Reorderer](reorder.vive)

Configure FFmpeg with `--enable-libvive-rm-sipr`, the RM and Matroska
demuxers, and the SIPR decoder. The upstream target `make fate-sipr` exercises
all four original bit-rate fixtures. The public Matroska check covers all
four packet sizes and truncated groups through seekable and streaming input.

```sh
python3 ports/ffmpeg/realmedia/sipr/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/sipr" --report "$WORK/sipr.json"
```
