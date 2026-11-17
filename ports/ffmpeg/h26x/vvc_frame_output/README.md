# VVC picture startup and output

[The picture lifecycle](picture.vive) updates temporal picture order, consumes prefix SEI, obtains the current reference, attaches metadata and prepares a grain output buffer. It then bumps and outputs reference pictures, builds the slice reference list and starts the frame thread. A failure releases any reference already acquired. A prefix SEI failure stops the metadata scan and allows picture startup to proceed.

At frame end, Surface selects H.274 or AOM grain synthesis. A requested decoded-picture hash applies to the original decoded pixels. A mismatch is logged, and the decoder’s `explode` setting determines whether to return that error. Hardware frames skip software grain and checksum verification. [The adapter](adapter.h) supplies typed fields and calls FFmpeg’s reference-picture, buffer and scheduler services.

```sh
python3 ports/ffmpeg/h26x/vvc_frame_output/build.py stock --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_frame_output/build.py vive --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_frame_output/check.py "$build/stock" "$build/vive" \
  --picture-hash "$samples/vvc-conformance/PHSH_B_1.bit" \
  --film-grain "$samples/vvc-conformance/CodingToolsSets_A_2.bit"
make -C "$build/vive" SAMPLES="$samples" fate-vvc
```

The direct comparison calls the original and checked decoder entry points with controlled service failures and records state, return codes and call order. The stream comparisons run the real services, including valid and corrupt picture hashes, decoded metadata and visibly applied grain.
