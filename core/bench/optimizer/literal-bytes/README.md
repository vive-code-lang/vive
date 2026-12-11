# Fixed-offset byte fields

[Measured WAV, PNG and MD5 results](RESULTS.md)

Ordinary `bytes.read` and `bytes.write` compute the required byte length at compile time when the source offset is a literal. The calculation uses natural numbers. A representable endpoint becomes one comparison against the view length. An endpoint above the largest host length takes the instruction’s existing failure edge. A store still checks that its value fits the chosen layout before writing any bytes. Variable offsets retain the checked subtraction.

When a procedure begins by reading fixed fields from the same byte formal, the compiler can test the largest required length once at entry. It follows up to 24 consecutive instructions. Each read must write a local word. An intervening comparison may test the last word read against a literal in either argument order. Every failure must go directly to the same ordinary refusal. The compiler keeps the original instructions at their labels, so branches into the body still execute their original checks.

A WAV parser, for example, reads four-byte fields at offsets 0, 4 and 8 and compares the first field with `RIFF`. If fewer than 12 bytes are present, the call must refuse regardless of the fields already read. Reading into a caller-visible word, writing through a mutable view or taking a recovery branch can make a partial result observable. Such an instruction ends the prefix. [WAV parser](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/wav_stream.vive) · [PNG header](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/png_file.vive) · [MD5 state](../../../std/md5.vive)

`BytePrefix.Chain.short` connects the selected program counters to the Core machine’s `advance` and `exec`. The original execution reaches the refusal with the same memory, continuation stack and formal slots, after a bounded number of steps. A root returns false. Inside a call, `Entry.called_refuses` proves that restoring projected parent views and copying formal slots back produces exactly the original caller frame. `byteExtent?_fits` relates the native unsigned threshold to the mathematical byte length. The emitted C, the host’s backing storage and the C compiler remain trusted. [Checked selection](../../../Vive/Core/BytePrefix.lean) · [Refusal proofs](../../../Vive/Core/BytePrefix/Reference.lean) · [Reference machine](../../../Vive/Core/Reference/Machine/Execution.lean)

Fetch the WAV and PNG inputs with `./benchmarks/bench inputs ffmpeg` from the repository root. Run these checks from `core/` on Linux with the pinned Lean toolchain and a C compiler. The first driver checks every endian layout, exact-fit and unrepresentable endpoints, old word values after failed reads, and complete writes against a protected page. It also forces the portable byte-order path. The second compares real WAV, PNG and MD5 inputs and nested short/recovery paths with the reference machine. Its native host checks all returned words and the complete view, including bytes written before refusal.

```sh
lake build
python3 bench/optimizer/literal-bytes/check.py
python3 bench/optimizer/literal-bytes/paths.py
python3 bench/optimizer/literal-bytes/check.py --cc gcc --sanitize
python3 bench/optimizer/literal-bytes/paths.py --cc gcc --sanitize
```
