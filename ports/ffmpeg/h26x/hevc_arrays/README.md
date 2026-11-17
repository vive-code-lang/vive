# HEVC picture storage

Each active sequence parameter set determines how many coding, transform and prediction blocks fit in a picture. The registered decoder uses Surface to size the per-layer arrays and motion/reference pools, reserve chroma-dependent SAO storage, release the previous configuration and install the new prediction and DSP tables. An allocation failure releases every acquired resource before the new parameter sets become visible. The native adapter binds typed fields to FFmpeg’s allocator, RefStruct and DSP APIs. [Storage plan](arrays.vive) · [FFmpeg adapter](hevc_arrays_adapter.h) · [Pinned source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/hevc/hevcdec.c)

Set `archive` to the FFmpeg 8.1.1 archive and `samples` to the FATE sample directory, then run from the repository root.

```sh
port=ports/ffmpeg/h26x/hevc_arrays
build=/tmp/vive-hevc-arrays
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/link/libvive_hevc_arrays.a"
make -C "$build/vive" SAMPLES="$samples" fate-hevc
```

The differential compiles the original allocation functions and compares resource sizes, zero initialization, release order, retained parameter sets and DSP initialization across chroma formats, depths, odd dimensions, an empty configuration and each refused acquisition.
