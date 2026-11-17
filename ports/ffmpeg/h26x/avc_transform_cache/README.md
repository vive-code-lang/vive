# AVC transform choices and coefficient history

Both the CAVLC and CABAC decoders publish coefficient counts to the current picture. [coefficients.vive](coefficients.vive) copies four rows for luma and full-height chroma. Vertically subsampled chroma publishes the first two rows of each plane, preserving the unused rows.

The optional `avc-transform-cache` feature also gives the original inter decoders the same subpartition transform-eligibility rule used by the checked inter schedulers. It checks the four actual partition descriptors against the SPS direct-inference setting. [Shared partition geometry](../partition_cache.vive)

The direct comparison checks every combination of four B-slice subpartition types at both SPS settings. It compares the whole coefficient history, including untouched neighbors, for the supported chroma layouts. Run it with a configured stock FFmpeg 8.1.1 build.

```sh
export PYTHONPATH=ports/ffmpeg
OUT=/tmp/vive-avc-transform
python3 -m h26x.avc_transform_cache.build --no-local-exports "$OUT"
make -s -C "$STOCK" -f Makefile -f "$PWD/ports/ffmpeg/h26x/service_check.mk" \
  CHECK_SOURCE="$PWD/ports/ffmpeg/h26x/avc_transform_cache/check.c" \
  CHECK_LIB="$OUT/libvive_avc_transform_cache.a" CHECK_OUT="$OUT/compare" "$OUT/compare"
"$OUT/compare"
```
