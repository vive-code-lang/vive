# Registered PCM24 artifact sizes

The original FFmpeg 8.1.1 experiment substituted two checked procedures for the signed, big-endian 24-bit PCM codec. This receiver measures the static archive and its two members, the registered `libavcodec/pcm.o` in each build, and both complete FFmpeg executables. It uses the historical section counter and checks a complete 15-byte encode/decode round trip through each registration. The earlier callback clocks and the three-way direct-`memcpy` experiment have their own records. [Original build and controls](../../../../../../ports/ffmpeg/upstream/pcm24.md) · [Original size and timing record](../../../../../../ports/ffmpeg/results/pcm24/upstream-benchmark.json)

~~~sh
./benchmarks/bench study ffmpeg-pcm24-registered-artifacts --cache /tmp/pcm24-artifacts
~~~

The first invocation stages the original port at `e60435bca`, builds its SDK-macro exporter at `88f4d5bec` with Lean 4.19.0, and invokes the original two-arm FFmpeg build. It downloads upstream Git revision `239f2c733`. The C compiler, `ar`, `size`, `make` and the FFmpeg configuration prerequisites must be installed. On Linux x86-64 the original configuration uses NASM. Later invocations read the completed products. Use `--archive` for an existing FFmpeg codeload archive, `--native-c` for an already-built 88f4d5bec exporter, or `--stage-only` to restore the two public source revisions and their original license files.

To examine an original `pcm24_build.py` output directory, pass `--retained-sdk PATH`. The receiver extracts the two members from the archive and measures both FFmpeg executables directly. If cleanup removed `libavcodec/pcm.o`, the receiver reissues that one translation unit using its saved configure and make recipe. The JSON records which objects were reissued.

The original M5 archive is 2,760 bytes. Its 976-byte decode member contains 388 bytes of machine code, and its 1,472-byte encode member contains 636. The retained stock and substituted FFmpeg programs occupy 3,223,416 and 3,223,544 bytes. Reissuing the registered codec objects with Apple Clang 21.0.0 build 2100.4.1.1 reproduced their original file/text extents of 21,520/12,716 and 21,032/12,136 bytes. The archived build used Apple Clang 21.0.0 build 2100.3.34.2.

The public 88f4d5bec issuer produced the original C bytes for both entries. Recompiling them on the M5 preserved both members' machine code. Each full object differs by one byte in the Mach-O SDK version, from 27.0 to 27.2. The source-host ledger retains the original archive, complete executables, reissued codec objects and the two section comparisons under `payloads/ffmpeg-pcm24-artifacts-m5`. [Qualification](qualification.json)
