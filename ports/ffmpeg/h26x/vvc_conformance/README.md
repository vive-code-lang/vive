# H.266 conformance streams

Run the same compressed stream through each FFmpeg build and compare the decoded output with the H.266 final-draft reference. The client links the public libavformat, libavcodec and libavutil APIs from each build. It needs the software VVC decoder and VVC demuxer.

```sh
python3 ports/ffmpeg/h26x/vvc_conformance/check.py \
  --build stock=/tmp/ffmpeg-stock --build surface=/tmp/ffmpeg-surface \
  /tmp/streams/PALETTE_*.zip
```

Use an official ZIP or an extracted bitstream beside its matching `.opl` and `.yuv.md5`. The runner compares picture dimensions and Y, Cb and Cr digests in display order, then checks the digest of the entire decoded stream. A mismatch identifies the build, bitstream, output frame, reference layer and picture order count, and the first differing component. A failed build or comparison sets a nonzero exit status. [ITU H.266 FDIS bitstreams](https://www.itu.int/wftp3/av-arch/jvet-site/bitstream_exchange/VVC/FDIS/)

The client applies the conformance crop and reads only active samples. It handles chroma subsampling, signed strides and high-bit-depth component storage. It feeds each plane to both MD5 contexts as it decodes. Only the compressed input and the small per-picture records need temporary storage.
