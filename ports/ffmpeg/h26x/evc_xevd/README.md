# EVC decoder adapter

FFmpeg’s registered EVC decoder uses Surface for decoder setup, packet rotation, NAL submission, stream configuration, image delivery and draining. The XEVD library supplies the decoded image. Surface copies its active rows into the FFmpeg frame, preserving padding and signed strides, and releases the packet retained with the image after copying its metadata. The FFmpeg buffer and packet services and the external decoder use their native APIs. [Decoder](decoder.vive) · [Plane transfer](plane.vive) · [FFmpeg 8.1.1 implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/libxevd.c)

Build with an installed `xevd` pkg-config package. On macOS the linked tools need a runpath to the library when FFmpeg’s FATE shell starts them.

```sh
port=ports/ffmpeg/h26x/evc_xevd
build=/tmp/vive-evc-decoder
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" "$samples/evc/akiyo_cif.evc"
make -C "$build/vive" SAMPLES="$samples" fate-lavf-fate-evc.mp4
```

On M5 Max, FFmpeg and Surface both decoded the 300-frame Akiyo sample in raw EVC and MP4 form with one and four decoder threads. All 3,600 plane observations matched byte for byte, along with timestamps and frame flags. Another 124 SDK histories reproduced picture reordering, malformed input, failed buffer and SDK operations, format changes and all four source/destination stride directions. The remux FATE test passed on both builds. These runs used [XEVD 0.8.0 at 8fa744e8](https://github.com/mpeg5/xevd/tree/8fa744e865e9bdb94a5d5da6a4ab18268cdc4bb4).

The combined EVC build reproduced one upstream failure on an XEVE-generated stream containing SEI. Both FFmpeg 8.1.1 and the Surface adapter returned success after an access unit that yielded no image. FFmpeg then aborted at its frame-buffer assertion. This stream contributes no decoded-plane comparisons.
