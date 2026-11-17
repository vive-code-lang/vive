# VVC slice contexts

[Slice storage](storage.vive) grows the context table and records the number of fully initialized entries after an allocation failure. Each occupied context owns its coded-slice references and CABAC entry-point array. [Entry-point setup](entries.vive) discounts emulation-prevention bytes, initializes each arithmetic decoder and labels its coding-tree units in raster order. The adapter supplies borrowed views of the existing arrays.

[Symmetric motion-vector prediction](references.vive) scans each reference list once to find the closest short-term picture in both directions. It orders signed picture counts before subtracting. FFmpeg 8.1.1 subtracted into a signed 32-bit integer, which could select the opposite neighbor for distant pictures. The [native control](native-poc-distance.patch) widens that difference.

```sh
python3 ports/ffmpeg/h26x/vvc_slice_context/build.py stock --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_slice_context/build.py vive --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_slice_context/check.py "$build/stock" "$build/vive"
make -C "$build/vive" SAMPLES="$samples" fate-vvc
```

The direct check compares CABAC ranges, cursors and coded-unit labels, slice allocation retries, ownership and release order, and reference selection through the full signed picture-order range.
