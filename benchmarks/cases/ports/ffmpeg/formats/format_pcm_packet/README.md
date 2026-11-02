# Raw PCM packet sizing

The registered ffprobe comparison read 64 KiB and 16 MiB of 44.1-kHz, stereo, signed 16-bit PCM and printed every packet. This case runs the checked size decision used for every 16,384-byte read. AVIO reads, seek arithmetic, FFprobe output and startup belong to the original process measurement. [Registered policy](../../../../../../ports/ffmpeg/pcm/format/packet.vive)
