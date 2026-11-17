# VVC container records and samples

`--enable-libvive-vvc-mux` installs the Surface implementation of `libavformat/vvc.c`. The MOV and MP4 muxers use it to convert Annex B samples, remove in-band parameter sets when required, collect configuration, and serialize the VVC profile, tier, level, subprofiles and NAL arrays. An existing vvcC record passes through unchanged. The HEVC and VVC muxers share the length-prefixed NAL reader and FFmpeg’s AVIO and dynamic-buffer bindings. [Collection and packet conversion](record.vive) · [Parameter-set syntax](parameters/parameters.vive) · [Configuration writer](writer/writer.vive) · [Pinned source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/vvc.c)

```sh
port=ports/ffmpeg/h26x/vvc_mux
build=/tmp/vive-vvc-mux
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
clips=("$samples"/vvc-conformance/{10b422_L_5,DCI_A_3,OPI_B_3,HRD_A_3}.bit "$samples"/vvc/{Hierarchical.bit,vvc-16bit-mc.vvc})
python3 "$port/check.py" "$build/stock" "$build/vive" "${clips[@]}"
python3 "$port/parameters/check.py" "$build/stock" "$build/link/libvive_vvc_mux.a" "$samples"
python3 "$port/writer/check.py" "$build/stock" "$build/link/libvive_vvc_mux.a" "$samples"
python3 "$port/../mux_remux.py" "$build/stock" "$build/vive" "${clips[@]}" \
  --decoder-refusal OPI_B_3.bit --decoder-refusal vvc-16bit-mc.vvc
make -C "$build/vive" SAMPLES="$samples" fate-vvc
```

On Apple M5 Max the three parameter readers matched 8,814 original FFmpeg calls, including 704 complete FATE NALs. All 1,884 writer calls matched, including 845 partial AVIO writes and 277 validation refusals. The public interfaces matched stock on 5,992 configuration and sample calls and 123,360 trace lines.

Across six inputs and four container formats, 12 files matched byte for byte and 12 requests returned the same muxer error. Packet fields and 36 decoded frame checksums matched. The pinned decoder refused four of the 12 accepted files because of the OPI or 16-bit input features. For those failures, the comparison preserves diagnostics in each worker's order while allowing independent decoder, filter and encoder threads to exit in either order. With the Surface VVC and HEVC container writers and shared NAL service linked together, all 214 configured HEVC, VVC and enhanced-FLV FATE reports passed.
