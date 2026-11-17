# TwoLAME encoder wrapper

The checked wrapper selects TwoLAME's packed or planar entry point for float or signed 16-bit PCM. It applies FFmpeg's channel-mode and rate defaults, sets the VBR quality and other encoder options, and assigns packet timestamps and durations across delayed output and flushing. TwoLAME encodes the MP2 payload. FFmpeg enables the wrapper only when the build selects both TwoLAME and the checked MPEG audio provider. [Surface wrapper](twolame.vive) · [Native bindings](adapter.h)

On Apple M5 Max and F89 x86-64, TwoLAME 0.4.0 matched stock in all 22 public API cases and three FFmpeg commands per host. The API traces covered 123 packets and 106,525 packet bytes, known and unknown timestamps, a short final frame, an invalid bitrate, and a rejected packet allocation.
