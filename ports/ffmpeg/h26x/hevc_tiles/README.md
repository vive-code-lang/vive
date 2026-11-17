# HEVC tile and transform-block addressing

The decoder initializes these tables when it accepts a picture parameter set.
Surface builds uniform or explicit tile boundaries, the column lookup, both
permutations between tile-scan and raster order, tile IDs, tile origins and
the padded Morton-order map used for neighboring transform blocks.

The frame traversal visits each coding-tree block once in tile order and
writes its forward and reverse mappings together. The C adapter allocates
FFmpeg’s original arrays and passes them to the checked workers. It preserves
the decoder’s allocation and initialization order on failure.

```sh
python3 ports/ffmpeg/h26x/hevc_tiles/build.py stock --out /tmp/hevc-tiles --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/h26x/hevc_tiles/build.py vive --out /tmp/hevc-tiles --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/h26x/hevc_tiles/check.py /tmp/hevc-tiles/stock /tmp/hevc-tiles/vive
make -C /tmp/hevc-tiles/vive SAMPLES="$FATE_SAMPLES" fate-hevc-conformance-TILES_A_Cisco_2 fate-hevc-conformance-TILES_B_Cisco_1
```

The direct comparison calls the original private FFmpeg initializer in each
build. It checks every array, the interior pointer offset, the allocation
state and the return value with explicit, uniform and preallocated tiles.
