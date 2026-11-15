# RIFF INFO in the filtered WAVE command

The standalone command decodes stereo μ-law WAVE audio, applies fixed-point volume to signed 16-bit samples, and encodes μ-law WAVE output. Vive stores each RIFF INFO entry in an owning vector with a packed byte value. Replacing a duplicate removes and drops the displaced entry before appending its replacement. The resulting order matters when two input tags map to the same output tag. Empty values are omitted. [Metadata implementation](info.vive) · [Host adapter](info.c)

File input can include tags after audio. On a pipe the output header contains only tags seen before audio. The host retains the serialized metadata so it can update seekable output without parsing twice. On stdout the LIST size follows FFmpeg’s 32 KiB AVIO flush boundary.

Build the public Core compiler with the Lean version in `core/lean-toolchain`. From the repository root, select an unmodified FFmpeg 8.1.1 binary with the WAVE, μ-law and volume components. The following commands use a disposable output directory.

```sh
(cd core && lake build nativeC)
python3 ports/ffmpeg/build.py --audio-only --cc cc --out "$OUT/release"
cc -std=c11 -O2 -Icore/runtime -I"$OUT/release" \
  ports/ffmpeg/wave/info_alloc.c -o "$OUT/release/info-alloc"
python3 ports/ffmpeg/wave/info_check.py --stock "$FFMPEG" \
  --app "$OUT/release/vive-ffmpeg" --alloc-probe "$OUT/release/info-alloc" --out "$OUT/info"
python3 ports/ffmpeg/wave/volume_pipeline.py --stock "$FFMPEG" \
  --app "$OUT/release/vive-ffmpeg" --out "$OUT/volume"
```

The comparison generates RIFF inputs locally and checks complete output bytes for regular files and pipes. Its cases cover duplicate and aliased tags, odd padding, embedded NULs, metadata on either side of audio, and tags that cross a stdout flush. The allocator probe refuses each allocation in turn and checks that both successful and failed calls release their entries. [Metadata cases](info_check.py) · [Allocation probe](info_alloc.c) · [Audio and streaming cases](volume_pipeline.py)

The RIFF INFO implementation follows FFmpeg 8.1.1’s RIFF tag conversion, parsing and writing. The INFO module and adapter carry LGPL-2.1-or-later notices. [Upstream tag conversion](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/riff.c) · [Upstream reader](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/riffdec.c) · [Upstream writer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/riffenc.c) · [License](../upstream/licenses/COPYING.LGPLv2.1)

Set `$OUT` to a scratch directory and `$FFMPEG` to the stock executable. The allocation probe is built separately from the command because it tests ownership and release behavior directly.
