# H.264 B-slice direct motion

A B slice can derive motion from its neighbors or from its colocated reference picture. With `--enable-libvive-avc-direct`, FFmpeg’s three entry points in `h264_direct.c` use Surface for both approaches, the distance factors and the frame/field reference maps. [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_direct.c)

[references.vive](references.vive) publishes the current picture's reference identities before thread setup finishes. It computes the temporal scale factors and maps colocated frame and field references into L0. [motion.vive](motion.vive) maps the current macroblock onto the reference picture, selects the appropriate frame or field rows and indices, and writes the motion and reference caches. The spatial path selects neighboring reference indices and median motion components. The temporal path scales the colocated vectors. The native adapter reads FFmpeg's AV structures and waits on the frame-thread progress handle when the Surface worker requests a row.

From the repository root, specify the pinned FFmpeg codeload archive and the FATE samples checkout. The direct comparison links the candidate workers with the independent stock implementation and checks the entire affected cache after each call.

```sh
provider=ports/ffmpeg/h26x/avc_direct
out=/tmp/vive-avc-direct
for mode in stock vive; do
  python3 "$provider/build.py" "$mode" --out "$out" --archive "$archive" --core core --native "$PWD/core/.lake/build/bin/nativeC"
done
python3 "$provider/check.py" "$out/stock" "$out/vive" "$out/link/libvive_avc_direct.a" \
    "$samples/h264-conformance/CABA3_SVA_B.264" "$samples/h264-conformance/CAMP_MOT_MBAFF_L30.26l"
```

The stream comparison checks decoded frames and frame metadata and exercises both single-threaded and frame-threaded decoding. The direct test covers spatial and temporal macroblocks, signed vector extremes, unavailable neighbors, submacroblock shapes, MBAFF, colocated reference parity and the shared distance maps.
