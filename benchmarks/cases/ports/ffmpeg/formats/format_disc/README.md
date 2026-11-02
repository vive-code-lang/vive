# Blu-ray PCM framing

The full DVD and Blu-ray codec cohort encoded and decoded stereo and 5.1 PCM at 16 and 24 bits. This case runs the checked Blu-ray packet-header writer on those four encoder configurations. It checks the emitted header, physical payload length and channel assignment. PCM sample reordering, FFmpeg encoding, decoding and the VOB/M2TS writers belong to the original process timer. [Framing procedure](../../../../../../ports/ffmpeg/pcm/disc/framing/framing.vive)
