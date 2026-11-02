# AIFF packet size and timestamps

The original whole-command cohort used 4,097, 262,147 and 2,097,153 stereo S16BE frames. This case replays every 4 KiB packet position and the three short tails, checking byte count, PTS and duration. It isolates the checked packet policy from I/O and process startup. [Original data sizes](../../../../../../ports/ffmpeg/aiff/bench.py) · [Whole commands](../../../../../../ports/ffmpeg/aiff/macos-timing.json)
