# Raw PCM packet custody

The registered FFprobe study reads stereo s16le at 44.1 kHz in 16,384-byte packets. This fast case drives the checked receive/take/publish handoff with a common in-memory provider, including original short, empty and complete read effects. It checks all payload bytes, returned status, file position and published flags. The historical process also includes FFmpeg storage, native AVIO and CSV output. [Current packet handoff](../../../../../../ports/ffmpeg/avformat/packet/read.vive) · [FFmpeg provider](../../../../../../ports/ffmpeg/avformat/packet/ffmpeg.patch)
