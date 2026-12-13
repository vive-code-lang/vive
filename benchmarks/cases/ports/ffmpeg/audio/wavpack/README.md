# WavPack residual flags

`wavpack-sign` measures the cost of reading individual bits at positions recorded during WavPack decoding. Each native call reads 16 flags, least significant bit first within each byte. The reported nanoseconds per bit include advancing the cursor between reads, packing the flags and computing the driver checksum. [Case definition](case.toml) · [Vive procedure](flags.vive) · [Bit reader](../../../../../../core/std/bit_reader_le.vive)

From the repository root, use `check` to compare all implementations against the recorded positions and `run` to time complete batches. [Suite setup and comparisons](../../../../../README.md)

```sh
./benchmarks/bench check wavpack-sign
./benchmarks/bench run wavpack-sign
```

## Where the bits come from

Three operations use the same one-bit read. `tail` extends a truncated binary code, `wv_midpoint` chooses a half-interval during hybrid decoding, and `decode_channel` reads the sign. The driver stores the residual bytes and a bitmap marking the cursor just before each read in two 256-sample mono clips at 8 kHz. [Decoder](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/wavpack/decoder/residual.vive) · [Fixture and driver](workload.cpp)

| Encoder and mode | Residual bytes | Tail reads | Midpoint reads | Sign reads |
| --- | ---: | ---: | ---: | ---: |
| FFmpeg 8.1.1, lossless 16-bit | 200 | 167 | 0 | 256 |
| WavPack 5.9.0, hybrid 24-bit at 4 bits/sample | 136 | 0 | 521 | 256 |

The 423 lossless reads and 777 hybrid reads produce 27 and 49 batches respectively. The last batch for each clip overlaps the preceding batch to include the final reads. The driver shuffles the batches using the sample seed.

## How the check catches a cursor error

The [worker](flags.vive) gets a starting position and 15 four-bit gaps. Its loop stops at the first refused read. The driver computes the expected bits directly from their absolute positions in the bitmap. It checks each batch at every input length from zero to the full payload, plus five cases covering an empty view, the last bit and cursors at or beyond the end. On a short input the procedure returns `complete = 0`, the packed prefix and the cursor of the failed read. A leading one in the packed word distinguishes an empty prefix from one or more zero bits.

For the PCM generation formulas, decoder revision and trace validation, see the [original capture notes](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/ffmpeg/audio/wavpack/README.md). For the effect on full decoder CPU time, see the [one-bit reader experiment](https://github.com/vive-code-lang/vive/issues/33) and the [hybrid decode comparison](https://github.com/vive-code-lang/vive/issues/35).
