# VVC access units

[The decoder](access.vive) reads a coded fragment, dispatches its NAL units and prepares each slice. The first slice establishes frame parameters, negotiates pixel format, applies the conformance window and starts the picture. Subsequent slices use that reference when building their lists. The decoder also handles adaptation parameter sets, suffix SEI and end-of-sequence markers. Prefix SEI belongs to [picture startup](../vvc_frame_output/README.md).

FFmpeg 8.1.1 logged a missing first slice but returned the previous, successful header status. The Surface implementation and [corrected native control](native-missing-slice.patch) reject the incomplete picture before handing a slice with no reference to the next stage.

```sh
python3 ports/ffmpeg/h26x/vvc_access_units/build.py stock --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_access_units/build.py vive --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_access_units/check.py "$build/stock" "$build/vive"
make -C "$build/vive" SAMPLES="$samples" fate-vvc
```

The direct oracle compares returned status, published dimensions, retained references, hardware callbacks and codec-service order, including individual service failures. It simulates a VAAPI format offer independently of the machine’s installed accelerators.
