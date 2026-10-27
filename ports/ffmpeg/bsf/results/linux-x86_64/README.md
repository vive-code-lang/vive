# Registered bitstream filters on Linux x86-64

The four FFmpeg 8.1.1 filters at Vive source `e9344b768e9558168acc580b3589037b9497c057` ran on Linux with Ubuntu Clang 18.1.3. The Core compiler and runtime came from `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7`, built with Lean 4.19.0. The checked filter object and its registered FFmpeg callback were instrumented with nonrecovering ASan and UBSan. The stock libraries used normal build flags. This was a correctness run on a shared Xeon.

Each of stock, production, diagnostic and sanitized clients exercised all 65,536 encode lengths and 196,608 declared/physical decode-length combinations. Twenty retained-reference cases covered successful transfers, malformed input, and three distinct allocation or property-copy failures. Eight real file/pipe conversions matched on both binaries. On a too-short final sample both published `xy` and exited 183. The source-only changes altered the output slice and length header independently. [MOV subtitle results](movsub.json)

The same native builds matched 612 original packet layouts in each of the three chomp/dump modes and nine packet-lifetime paths. The compiler rejected ten invalid ownership changes. Linux EAGAIN and the actual tool/host properties are preserved in these receipts. [Packet custody results](custody.json)
