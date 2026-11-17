# Open Sound System

The registered OSS input and output use Surface for driver negotiation, capture
timestamps, stereo inversion, playback buffering, and retry/short-write
handling. The host headers bind the OSS ioctls, FFmpeg packet storage, clocks
and file descriptor operations.

On Linux, run `python3 ports/ffmpeg/avdevice/oss/check.py --stock STOCK --vive CHECKED`.
The fixture links both FFmpeg builds to an in-memory sound device, exercises
ordinary capture and playback against stock, and checks that partial writes
deliver a complete block. A driver without GETFMTS can still accept SETFMT.
