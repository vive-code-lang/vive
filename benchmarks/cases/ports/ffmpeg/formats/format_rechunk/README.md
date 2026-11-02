# PCM rechunk packet decisions

The registered cohort used 36,000-byte D-Cinema packets, then six-channel 96-kHz s16le with 64-sample, 4,096-sample and 30,000/1,001-frame/s output boundaries. The fast cases replay the complete short stream and six full packets from the large stream. The raw PCM reader supplies 98,304-byte packets. Setup checks the amount and operation for every fetch, allocation, append, split and whole-packet move. The historical process also performs AVPacket allocation, copying and mux I/O. [Checked packet policy](../../../../../../ports/ffmpeg/bsf/pcm_rechunk/policy.vive)
