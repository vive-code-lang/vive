# Source and license notices

Original Vive compiler changes and benchmark drivers use the repository license, Apache 2.0 with the LLVM exception. Retained third-party source and patch context preserve their upstream terms. See the [project license](../../../../../../LICENSE) and [project notice](../../../../../../NOTICE).

The resampler registration patch contains context from the FFmpeg project. It was written against FFmpeg 8.1.1, revision `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. FFmpeg’s libswresample and libavutil code retains its upstream copyright and LGPL terms. The receiver builds these libraries from the selected upstream checkout. The repository includes the [upstream notices and license texts](../../../../../../ports/ffmpeg/upstream/licenses).

The PCM, callback buffers, gray packets and FFV1 v3 frames are retained outputs of the original deterministic test generators. The C, C++ and Rust FIR providers run the same checked callback ABI. The C++ and Rust controls implement the arithmetic independently. The original compiler patches let each receiver export the checked programs from public source.
