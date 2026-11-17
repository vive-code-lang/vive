# H.274 decoded-picture hashes

VVC can carry a decoded-picture hash for each plane. With `-err_detect crccheck`, FFmpeg verifies the reconstructed picture against the SEI. Adding `explode` makes a mismatch fail decoding.

[context.vive](context.vive) selects the digest, keeps its context across pictures, visits coded plane dimensions in order and returns the first mismatch. [plane.vive](plane.vive) implements the augmented CCITT CRC and the coordinate-masked checksum. MD5 is compiled from the [shared HEVC plane procedure](../hevc_frame_output/hash.vive), including its normalization of high-depth sample bytes. [adapter.h](adapter.h) supplies the FFmpeg frame views and allocation services.

MD5 allocation can fail after FFmpeg has published an otherwise valid context. A retry initializes that same context. On a big-endian host the context can also own a row conversion buffer. The Surface destructor releases that buffer before freeing the context that contains its pointer.

```sh
python3 ports/ffmpeg/h26x/h274_hash/build.py stock --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/h274_hash/build.py vive  --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/h274_hash/check.py "$build/stock" "$build/vive" \
  --vvc "$samples/vvc-conformance/PHSH_B_1.bit"
```

The checker derives three independent hashes from stock decoded pixels, rewrites each suffix SEI and repeats decoding with both binaries. Flipping one hash bit exercises each decoder’s error path. The direct API cases cover context reuse, failed allocations, independently reversed plane strides, and cropped coded dimensions. The plane tests also construct little- and big-endian samples on the current machine.
