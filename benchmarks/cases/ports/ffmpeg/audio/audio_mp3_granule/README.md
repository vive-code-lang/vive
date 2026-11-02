# Portable MP3 IMDCT granule

One call restores and transforms 576 binary32 spectrum values with FFmpeg's portable 36-point factorization. The two inputs exercise all 32 active bands and a 12-band prefix followed by 20 inactive overlap drains. The host checks every mutated spectrum value, all 576 time-major PCM and history values, the last band's scratch and both returned band counts. Short buffers for each of the six views must refuse before writing.

The original source and whole-process study are at `2331f9585:ports/ffmpeg/mpaudio/float/imdct.vive` and `2331f9585:ports/ffmpeg/mpaudio/float/imdct-benchmark.json`. The wrapper selects ordinary long blocks and the portable callback. The historical vector callbacks use distinct grouped and remainder factorizations. Fixture extraction and the two original rounding configurations are described in [the audio measurement notes](../../../../../studies/ffmpeg/audio/README.md).
