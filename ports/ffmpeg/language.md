# What the media port changed in Vive

The compiler work here came from running checked Vive inside FFmpeg's own codec and format callbacks. The port also has a standalone CLI, which provides a way to exercise complete transformations. The pinned FFmpeg registry gives a reproducible list of remaining components. Each supported profile has its own corpus and failure cases. [Port and inventory](README.md)

## Compiling packed media

`bytes` and `mutbytes` admit nonescaping host buffers with a checked length. A native export refuses overlapping writable ranges. A procedure may synchronously lend a mutable view to read-only arguments, then resume writing after the call returns. Byte offsets, endian conversion and finite-width stores can be exercised under both the reference interpreter and generated C. Most C in the port adapts `FILE`, `AVFrame`, `AVPacket` and FFmpeg allocation lifetimes to those views. [Byte views](../../core/bench/byte-views/README.md)

The first G.711 arithmetic implementation spent about 7.4 times stock FFmpeg’s encode time on 4,096 samples. `tabulate` let the compiler calculate finite tables from the same checked scalar procedures, bringing that ratio to 2.30–2.32. Declaring a `map` with source and destination element layouts lets the compiler check the shape of the whole buffer once and perform unaligned-safe loads and stores in its inner loop. The reference still evaluates a checked loop with ordinary mapper failures. The final median ratios were 0.989 and 0.992 for the two encoders. The decoders measured 1.000 and 1.017. All four interquartile ranges included 1.0. These are paired Apple M5 Max `AVCodec` measurements. [Raw results and method](results/README.md) · [Map semantics](../../core/bench/byte-map/README.md)

`divmod` computes a quotient and a remainder from the original words. It can reuse either operand, checks both write permissions, and preserves both destinations when the divisor is zero. IMA used to count full and partial blocks with a handwritten binary division loop. After replacing that loop, the entire file went from 2,132 to 1,983 `o200k_base` tokens. YUV4MPEG2 uses the same operation for decimal frame rates, reduced fractions, seek offsets and packet timestamps. [Division semantics](../../core/bench/word-division/README.md) · [Measured source](results/source-spelling.json)

FLAC uses reusable MSB-first unsigned, signed and bounded unary reads. A failed read leaves the bit cursor untouched. The Rice decoder derives a unary limit from the valid residual range. A malformed 8 KiB zero suffix now refuses within 300 instructions in the reference interpreter. Frame decoding checks the header, padding and CRC before publishing PCM and releases channel scratch on refused allocations. [Bit reader](../../core/std/bit_reader.vive) · [Framing checks](flac_framing_check.py) · [Frame outcomes](results/flac/frames.json)

## Source and maintenance cost

| Workload or declaration | Earlier `o200k_base` tokens | Later tokens | Change |
|---|---:|---:|---|
| G.711, complete codec | 1,337 arithmetic, 1,672 table-only | 1,170 | Maps replace four packet loops |
| IMA step declaration, 89 entries | 1,048 | 242 | A width-checked literal table replaces unpacking logic |
| IMA, complete codec with the literal table | 2,132 | 1,983 | `divmod` replaces binary division |
| QOI, complete codec | 4,211 | 4,197 | Compact exits save 83 tokens; readable hexadecimal tags and masks add back 69 |

`ok = result err =` means the procedure retains its initially live arguments and adds `result` on success. QOI’s six public native exports produced identical C, optimized objects and a shared library before and after its spelling change. The two WAVE exports produced byte-identical C. Token counts include comments. They measure authored source, while agent prompts, troubleshooting turns, wall time to write a change and billed tokens have no matched experiment in these results. [Exact G.711 revisions](results/source-mapped.json) · [IMA declaration](results/ima/step-tokens.json) · [QOI and WAVE spellings](results/source-spelling.json)

## Differences that still matter

QOI timings depend on both content and host. The larger noisy photo took 1.085 and 1.103 times stock encode time in two Xeon runs, with decode ratios of 0.619 and 0.615. The two M5 runs for the same input gave encode ratios of 0.966 and 0.985 and decode ratios of 1.017 and 1.009. The repeating pattern compresses differently and has its own rows. IMA’s tested stereo 1,024-byte blocks measured 1.031 times stock on M5, while mono measured 0.619. A source-level count or a process-startup benchmark cannot stand in for these paired callback results. [Xeon QOI](results/qoi/bench/linux-x86_64/) · [M5 QOI](results/qoi/bench/) · [IMA packet timings](upstream/ima.md)

The paired language references document the checked Core operations and the prospective Surface lowering rules. The port compiles from Core Values source today. Surface-to-Core lowering, broad format coverage, and a proof covering native FFmpeg adapters remain open. [Core specification](../../core/spec/SPEC.md) · [Surface specification](../../surface/spec/SPEC.md)
