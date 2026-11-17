# VVC per-frame ownership

[The Surface context](context.vive) allocates the output frame, decoded-picture slots and coding-unit pools, and releases partially initialized contexts. Across frame threads, setup releases the destination reference before inheriting each previous image, grain buffer, parameter set, progress and motion reference. It replaces SEI after those transfers, clears IDR references and initializes the picture tables and DSP.

```sh
python3 ports/ffmpeg/h26x/vvc_frame_context/build.py stock --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_frame_context/build.py vive --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_frame_context/check.py "$build/stock" "$build/vive"
make -C "$build/vive" SAMPLES="$samples" fate-vvc
```

The direct comparison uses real AVFrame buffers and reference owners across acquisition failures, one- and three-context rings and IDR changes. It compares pixel bytes, live references, copied fields, partial state and teardown.
