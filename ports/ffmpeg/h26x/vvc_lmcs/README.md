# VVC luma mapping and chroma scaling

[The Surface implementation](mapping.vive) derives the forward and inverse luma tables, orders their partial writes on invalid parameter sets, maps each active luma pixel, and scales signed chroma residuals using the decoded luma neighbourhood. A cached virtual pipeline data unit reuses its chroma scale. The FFmpeg adapter exposes the active frame and its native sample layout, parameter-set fields and neighbour availability.

A 10- or 12-bit luma sample outside its active table returns `AVERROR_INVALIDDATA`. Earlier pixels in the block retain their mapped values. Inter prediction, combined inter/intra reconstruction and the inverse filter return this error through the frame worker.

From the repository root, set `OUT` to a scratch directory and `ARCHIVE` to the pinned FFmpeg 8.1.1 source tarball.

```sh
P=ports/ffmpeg/h26x/vvc_lmcs
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/check.py" "$OUT/stock" "$OUT/link/libvive_vvc_lmcs.a"
```

The direct check compares the original table, mapping and chroma callback bodies with the Surface workers. Cases cover missing and invalid APS data, retained output after a refusal, both stride directions, partial edge rows, changing neighbour availability, and cache hits. The registered decoder is covered by the upstream VVC FATE stream catalog, including APSLMCS_D_1.
