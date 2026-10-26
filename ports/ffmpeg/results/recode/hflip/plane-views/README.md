# Borrowing one pixel plane from a native frame

The filtered MPEG-4 command at `9e5bd7eff6890479ecba83b62c3e1c100e28e1a7` interprets FFmpeg plane pointers and strides in C and calls a checked horizontal flip for each visible row. The experiment puts the outer loop over rows in Core and calls the existing `hflip_row` for the pixels within each row. The timed command used the native outer loop and the historical compiler-generated C reverse-map traversal inside each row. [Native filter](../../../../recode/host.c) · [Checked row](../../../../hflip.vive) · [Native frame-ownership test](../../../../recode/hflip_frame_check.c)

The checked function takes two disjoint byte spans, visible width and row count, two stride magnitudes, and the source row order. Both spans start at their lowest-address visible row. The destination is top-down. Before writing, Core proves each last visible row fits by dividing the remaining length by the stride. This avoids overflow even for very large inputs. It then calls the shipped row filter on bounded windows and returns the row count. [Checked source](rows.vive)

**The native premise is explicit.** The caller establishes the actual address, extent and lifetime of each span and keeps the input planes and fresh output backing alive until the call returns. An opaque `RecodePicture` owns its frame shell. A decoder can still retain the pixel buffers. In the product, native preparation commits the fresh buffers to that shell only after every row succeeds. On internal refusal it preserves the original picture. The checked `rec_prepare_frame` then unreferences it and returns an empty shell. A successfully prepared frame stays prepared on encoder backpressure. [Checked transition](../../../../encode/codec.vive) · [Retry path](../../../../recode/stages.vive)

## Replay

Use a checkout containing this directory and a built Core compiler. Run from the repository root. The recorded run used macOS arm64, the compiler built from `07ba3363cd5da14675a82a273c0977d19c17fa09`, and the hflip sources at the product revision above. The default command uses ASan and UBSan and writes JSON to stdout.

```sh
python3 ports/ffmpeg/results/recode/hflip/plane-views/check.py --bin-dir core/.lake/build/bin
```

Add `--tokens` with Python's `tiktoken` package and its `o200k_base` vocabulary available to reproduce the source counts. Each count covers one complete UTF-8 file including comments and whitespace. The added walker has **371 tokens**. The shipped row map has 159 tokens and the five rejected sources total 256. The receipt lists the C and Python harness separately. No end-to-end timing was run for this experiment. [Recorded result](results.json)

The native fixture checks top-down and bottom-up padded rows against a scalar oracle, preserves padding and surrounding canaries, and refuses short spans, narrow strides, overflowing geometry and overlapping buffers without changing the destination or result word. A zero-row input succeeds. Five small negative programs try to store a borrowed view in a resource, mint a borrowed view through a foreign word handle, pass borrowed bytes to a word-only leaf, treat a picture as bytes, and use the same decoded picture after preparation. The vacant view output specifically fails the rule that borrowed byte parameters stay live on both exits. [Native cases](rows_check.c) · [Compiler rejections](rejected/)
