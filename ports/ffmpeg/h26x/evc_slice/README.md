# EVC slice headers and picture order

`--enable-libvive-evc-slice` uses Surface for the slice and picture-order functions shared by FFmpeg’s EVC parser and frame merger. Slice parsing resolves the active parameter sets, reads tile and adaptive loop filter syntax, and advances FFmpeg’s bit cursor. A rejected tile count preserves the fields parsed up to that point. [Slice syntax](header.vive) · [Native field bindings](evc_slice_adapter.h)

For explicit picture numbers the half-period wrap rule uses the preceding picture. For inferred numbers, temporal level `t > 0` occupies the decoding offsets from `2^(t-1)` through `2^t-1` in each group. Surface selects the next offset directly and derives the picture number with integer arithmetic. [Picture order](poc.vive) · [FFmpeg 8.1.1 source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/evc_parse.c)

```sh
port=ports/ffmpeg/h26x/evc_slice
build=/tmp/vive-evc-slice
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/link/libvive_evc_slice.a"
make -C "$build/vive" SAMPLES="$samples" fate-lavf-fate-evc.mp4
```

On M5 Max, 9,684 picture-order transitions and 3,589 slice parses matched the pinned functions, including final bit positions and all fields on 1,524 rejected inputs. The upstream EVC-to-MP4 FATE test passed. This test remuxes compressed video.
