# Adaptive FFVHuff Huffman lengths

FFmpeg rebuilds three native Huffman length tables per encoded frame in this adaptive, 16-bit planar workload. The original study timed the length generator inside its registered frame callback. The matched C frame and the checked Vive frame both called FFmpeg's `ff_huff_gen_len_table`. Its median exclusive share ranged from 89.44% to 89.60% across the two callers and two upstream sources. [Original observations](history.json)

The default clocks the matched native frame callback over twelve 352×288 frames and three interleaved pairs of whole-callback and section measurements. It uses the original four-frame pixel pattern, plane predictor and adaptive context. Keeping all three periods matters. The first four frames alone put 80.6% of the measured callback in the length generator. Twelve frames reproduced the original share on both source builds. Use `--frames 4` to inspect that first period and `--full` for the original seven groups on both upstream sources. [Qualified measurements](qualification.json)

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build huffman-lengths \
  --cache /tmp/vive-ffmpeg --archive /path/to/n8.1.1.tar.gz \
  --tool official-archive=/path/to/ffmpeg-8.1.1.tar.xz --cc clang --jobs 8
./benchmarks/bench study ffmpeg-port-huffman-lengths --cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-huffman-planner --cache /tmp/vive-ffmpeg
```

Preparation rebuilds the FFmpeg 8.1.1 Git and official release programs, then exports the checked procedure with its source-built Core issuer. Each timing group reports all nested region clocks, their call counts and the whole frame callback per frame. The uninstrumented and timed programs must produce identical complete NUT packets and frame CRCs.

The planner study independently checks the four-file R58 prototype. It saves the frequency table and all native code lengths from each actual frame call, then passes those bytes to the separately exported Vive procedure. The short check covers 12 tables and 196,608 lengths. With `--full`, it covers 36 tables and 589,824 lengths on each upstream source. This procedure had no registered encoder caller in the original release.

Pass `--artifacts NEW_DIRECTORY` to retain the exact input, complete reference packets or captured tables and the raw report. On Linux, `--cpu N` pins the observer and its children. [Source and licensing](NOTICE.md)
